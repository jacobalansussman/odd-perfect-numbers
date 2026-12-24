"""Offline tests. No network, GitHub writes or agent sessions."""
import json
from pathlib import Path
import tempfile
import unittest

import watch_reviews as w


def pull(**changes):
    repo = {"full_name": w.REPO}
    return dict({"state": "open", "draft": False, "number": 7, "title": w.PREFIX + " Test",
                 "head": {"repo": repo, "sha": "a" * 40},
                 "base": {"repo": repo, "ref": "main"}}, **changes)


def review(sha="a" * 40, result="REVISE", author=w.REVIEWER):
    return {"user": {"login": author}, "state": "COMMENTED", "commit_id": sha,
            "body": f"Untrusted text\r\n<!-- opn-handoff-review:{sha} -->\r\n"
                    f"<!-- opn-handoff-result:{result} -->"}


class Loop(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.data = Path(d.name)
        self.prs, self.live = [pull()], pull()
        self.reviews, self.comments, self.sent = [review()], [], []

    def get(self, path):
        if path == "pulls/7":
            return self.live
        if path.startswith("pulls?"):
            return self.prs
        if path.startswith("pulls/7/reviews?"):
            return self.reviews[:100] if path.endswith("page=1") else self.reviews[100:]
        if path.startswith("issues/7/comments?"):
            return self.comments
        raise AssertionError(path)

    def run_check(self):
        return w.check(self.get, self.data, self.sent.append)

    def test_revision_then_ready(self):
        self.assertEqual(self.run_check(), 1)
        self.assertEqual(self.run_check(), 0)
        self.assertNotIn("Untrusted text", self.sent[0])
        self.assertIn("REVISE", self.sent[0])
        self.live["head"]["sha"] = "b" * 40
        self.prs = [self.live]
        self.assertEqual(self.run_check(), 0)
        self.reviews.append(review("b" * 40, "READY"))
        self.assertEqual(self.run_check(), 1)
        self.assertIn("READY", self.sent[1])
        self.assertNotIn("push", self.sent[1])

    def test_top_level_fallback(self):
        self.reviews = []
        self.comments = [dict(review(result="BLOCKED"), state=None, commit_id=None)]
        self.assertEqual(self.run_check(), 1)
        self.assertIn("BLOCKED", self.sent[0])

    def test_no_stale_spoofed_or_dismissed_review(self):
        self.reviews = [review("b" * 40), review(author="outsider"),
                        dict(review(), state="DISMISSED"), dict(review(), commit_id="b"*40),
                        dict(review(), body="looks good")]
        self.assertEqual(self.run_check(), 0)

    def test_scope(self):
        self.prs = [pull(state="closed"), pull(title="other"), pull(draft=True),
                    pull(head={"repo": None}), pull(head={"repo": {"full_name": "other/repo"}}),
                    pull(base={"ref": "dev"})]
        self.assertEqual(self.run_check(), 0)

    def test_head_changed_while_reading(self):
        self.live["head"]["sha"] = "c" * 40
        self.assertEqual(self.run_check(), 0)

    def test_failed_dispatch_can_retry(self):
        def fail(_):
            raise OSError("test")
        with self.assertRaises(OSError):
            w.check(self.get, self.data, fail)
        self.assertEqual(self.run_check(), 1)

    def test_read_only_check_and_pagination(self):
        self.reviews = [review(author="stranger")] * 100 + [review()]
        self.assertEqual(w.check(self.get), 1)
        self.assertEqual(self.run_check(), 1)

    def test_stop_at_five_distinct_heads(self):
        self.reviews = [review(c * 40) for c in "abcde"]
        self.run_check()
        self.assertIn("BLOCKED", self.sent[0])

    def test_conflict_cannot_request_edits(self):
        self.comments = [review(result="READY")]
        self.run_check()
        self.assertIn("BLOCKED", self.sent[0])

    def test_one_time_setup(self):
        self.prs = []
        for _ in range(2):
            w.poll(self.get, self.data, self.sent.append, "onboarding")
        self.assertEqual(len(self.sent), 1)
        self.assertIn("setup check", self.sent[0])

    def test_real_review_skips_setup_ping(self):
        for _ in range(2):
            w.poll(self.get, self.data, self.sent.append, "onboarding")
        self.assertEqual(len(self.sent), 1)
        self.assertIn("REVISE", self.sent[0])

    def test_config(self):
        config = json.loads(Path(__file__).with_name("sidecar.json").read_text())
        self.assertEqual(config["args"][1], Path(w.__file__).name)
        self.assertEqual(config["args"][-1], "$" + "{conversation_id}")


if __name__ == "__main__":
    unittest.main()
