"""Stage the pinned effective abc proof and the same multiplier source as lean/."""
import hashlib
import pathlib
import shutil
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
revision = '25d68c071b4859f800ddbe07a3d51f37830104d2'
manifest = (here/'upstream.sha256').read_text().splitlines()
files = {}
for line in manifest:
    digest, path = line.split('  ', 1)
    if not path.startswith('OAI/') or '..' in pathlib.PurePosixPath(path).parts:
        raise ValueError(f'invalid path: {path}')
    files[path] = digest

if len(sys.argv) > 1:
    src = pathlib.Path(sys.argv[1]).resolve()
else:
    src = here/'.lake'/'upstream'
    src.mkdir(parents=True, exist_ok=True)

    def git(*args, stdin=None):
        subprocess.run(['git', '-C', str(src), *args], input=stdin, text=True, check=True)

    if not (src/'.git').exists():
        git('init', '-q')
        git('remote', 'add', 'origin', 'https://github.com/openai/math.git')
        git('config', 'remote.origin.promisor', 'true')
        git('config', 'remote.origin.partialclonefilter', 'blob:none')
        git('config', 'core.autocrlf', 'false')
    if not all((src/'lean'/path).is_file() for path in files):
        git('fetch', '--depth=1', '--filter=blob:none', 'origin', revision)
        patterns = ''.join('/lean/' + name + '\n' for name in files)
        git('sparse-checkout', 'set', '--no-cone', '--stdin', stdin=patterns)
        git('checkout', '--detach', revision)

if (src/'.git').exists():
    sha = subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip()
    if sha != revision:
        raise ValueError(f'expected {revision}, got {sha}')
for path, digest in files.items():
    data = (src/'lean'/path).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'upstream checksum mismatch: {path}')
    out = here/path
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_bytes(data)

dest = here/'V79Unconditional'/'MultiplierTransferOddPerfectV79.lean'
shutil.copyfile(here.parent/'lean'/'OddPerfect'/'Paper'/dest.name, dest)
print(f'Verified and staged {len(files)} upstream modules and the multiplier proof.')
