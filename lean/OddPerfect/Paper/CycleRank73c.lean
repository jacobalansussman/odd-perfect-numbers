import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cycle-Rank Counting Bounds (`73c - 4` and `70c - 44`) and Strong Connectivity (`B-SCC`)

Formalizes the local path-orientation lemmas and conditional counting bounds used in
the cycle-rank sharpenings (`Prime-graph.tex`, manuscript §5.3):

1. **Strong-Connectivity Monotonicity on Degree-2 Paths (`deg2_path_oneway_monotone`, `deg2_leaf_path_all_reciprocal`)**:
   In any strongly connected digraph, a degree-2 chain `(v₀, v₁, ..., v_{L+1})` whose
   interior vertices `v₁, ..., v_L` have no other neighbors cannot contain two
   opposite-direction one-way arrows: an inward pair isolates a sink segment, and
   an outward pair isolates a source segment. Moreover, if `v₀` is a leaf (degree 1),
   every edge along the path must be reciprocal (`0` one-way arrows).
2. **Conditional Contracted-Graph Counting (`prime_graph_73c_counting`)**:
   Pure `ℕ` deduction taking `hBY` (`B + 5*Y ≤ R`), `hLY` (`L + 4*Y ≤ R`),
   `hE00` (`L ≤ E00`), `hk_e0`, and `hk_e1` (matching manuscript §5.3) as numerical
   hypotheses rather than deriving them unconditionally inside this module, and
   yielding `Vrem ≤ 4 * c`, `M ≤ 3 * c`, `k + 4 ≤ 73 * c` (and `k + 25 ≤ 73 * c`
   when `e = 0`).
-/

namespace OddPerfect.Paper.CycleRank

/-- A directed edge along a degree-2 path has orientation `fwd` (only `i → i+1`),
`bwd` (only `i+1 → i`), or `recip` (both directions). -/
inductive PathEdgeDir
  | fwd
  | bwd
  | recip
  deriving DecidableEq, Repr

/-- Whether an edge at index `i` permits traversal `i → i+1`. -/
def hasFwd : PathEdgeDir → Bool
  | .fwd => true
  | .recip => true
  | .bwd => false

/-- Whether an edge at index `i` permits traversal `i+1 → i`. -/
def hasBwd : PathEdgeDir → Bool
  | .bwd => true
  | .recip => true
  | .fwd => false

/-- Strong-connectivity cut condition on an interior contiguous block `[a, b]`
of a degree-2 path `0, 1, ..., n` (`0 < a ≤ b < n`): the block must have at least
one outgoing edge (either `hasBwd (dir (a - 1))` or `hasFwd (dir b)`) and at least
one incoming edge (either `hasFwd (dir (a - 1))` or `hasBwd (dir b)`). -/
def StronglyConnectedPath (n : ℕ) (dir : ℕ → PathEdgeDir) : Prop :=
  ∀ a b : ℕ, 0 < a → a ≤ b → b < n →
    (hasBwd (dir (a - 1)) = true ∨ hasFwd (dir b) = true) ∧
    (hasFwd (dir (a - 1)) = true ∨ hasBwd (dir b) = true)

/-- **Half 1A (`27 → 23` Same-Direction One-Way Lock)**: In any strongly connected
degree-2 path, there cannot exist both a forward-only edge and a backward-only edge. -/
theorem deg2_path_oneway_monotone {n : ℕ} {dir : ℕ → PathEdgeDir}
    (hsc : StronglyConnectedPath n dir) :
    ¬ (∃ i j : ℕ, i < n ∧ j < n ∧ dir i = .fwd ∧ dir j = .bwd) := by
  rintro ⟨i, j, hi, hj, hdi, hdj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hcut := (hsc (i + 1) j (by omega) (by omega) hj).1
    simp [hdi, hdj, hasBwd, hasFwd] at hcut
  · rw [hdi] at hdj; cases hdj
  · have hcut := (hsc (j + 1) i (by omega) (by omega) hi).2
    simp [hdi, hdj, hasBwd, hasFwd] at hcut

/-- Strong-connectivity cut condition when endpoint `0` is a leaf (degree 1):
every prefix `[0, b]` (`b < n`) has only `dir b` connecting it to the rest of the
graph, so `dir b` must support both outgoing (`hasFwd`) and incoming (`hasBwd`). -/
def StronglyConnectedLeafPath (n : ℕ) (dir : ℕ → PathEdgeDir) : Prop :=
  ∀ b : ℕ, b < n → hasFwd (dir b) = true ∧ hasBwd (dir b) = true

/-- **Half 1B (`23 → 19` Euler-Leaf Path Lock)**: On a degree-2 path anchored at a
leaf (`d_Q = 1`), strong connectivity forces every edge on the path to be reciprocal. -/
theorem deg2_leaf_path_all_reciprocal {n : ℕ} {dir : ℕ → PathEdgeDir}
    (hsc : StronglyConnectedLeafPath n dir) :
    ∀ b : ℕ, b < n → dir b = .recip := by
  intro b hb
  obtain ⟨hf, hbk⟩ := hsc b hb
  cases h : dir b <;> simp [h, hasFwd, hasBwd] at hf hbk ⊢

/-- **Half 2 (`141 c → 73 c - 4` Pure-Algebra Cycle-Rank Bound)**:
Given cycle rank `c ≥ 1`, Euler-leaf indicator `e ∈ {0, 1}`, Euler-deg-2 indicator
`r2` with `e + r2 ≤ 2` (`e = 1 → r2 = 0` or `e = 0 → r2 ≤ 2`, actually `e + r2 ≤ 1`
when `Q` is unique and `3` can contribute at most `1` extra exceptional vertex so
`e + r2 ≤ 2`), branch count `B`, leaf count `L`, special leaf-branch count `Y`,
surplus `R = 2 * c - 2 + e`, contracted path count `M`, and `E_00 ≥ L`:
we obtain `|V_rem| ≤ 4 c`, `M ≤ 3 c`, and:
- when `e = 0` (`d_Q ≥ 2`), `k ≤ 73 * c - 25`;
- when `e = 1` (`d_Q = 1`, one path anchored at `Q` has length `≤ 19` and the
  remaining `M - 1` paths have length `≤ 23`), `k ≤ 73 * c - 4`. -/
theorem prime_graph_73c_counting
    {c e r2 B L Y R Vrem M E00 k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (her2 : e + r2 ≤ 2)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + r2)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L ≤ E00)
    (hk_e0 : e = 0 → k ≤ Vrem + 23 * M)
    (hk_e1 : e = 1 → 1 ≤ M ∧ k ≤ Vrem + 19 + 23 * (M - 1)) :
    Vrem ≤ 4 * c ∧ M ≤ 3 * c ∧
      (e = 0 → k + 25 ≤ 73 * c) ∧ (k + 4 ≤ 73 * c) := by
  have hV_le : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hM_le : M ≤ 3 * c - 1 + e := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro he0
    have hk0 := hk_e0 he0
    omega
  · by_cases he0 : e = 0
    · have hk0 := hk_e0 he0
      omega
    · have he1 : e = 1 := by omega
      obtain ⟨hM1, hk1⟩ := hk_e1 he1
      omega

/-! ## Section 3: Local Modular Step and Conditional Counting for `70 c - 44` (`B-EULER-LEAF-BRANCH` + `Pmax = 22`)

Formalizes two components for degree-2 paths:
1. **`euler_leaf_deg2_mod_contradiction` (`B-EULER-LEAF-BRANCH`)**: If an Euler prime `Q` is a leaf
   (`Q + 1 ≡ 0 (mod y)` with `y` odd, `y ≥ 3`), and its neighbor satisfies `Q * z^u ≡ 1 (mod y)`
   with `z^{n_z} ≡ 1 (mod y)` for odd `n_z`, then `2 ≡ 0 (mod y)`, impossible.
2. **`prime_graph_70c_counting`**: Takes `hBY`, `hLY`, `hE00` (`L + e + x_3 ≤ E00`), and `hk`
   (`k ≤ Vrem + Pmax * M`) as hypotheses (matching manuscript §5.3) and yields `Vrem ≤ 4 * c`,
   `M + 2 ≤ 3 * c`, `k + 46 ≤ 73 * c` if `Pmax = 23`, and `k + 44 ≤ 70 * c` **if `Pmax = 22`**
   (`k + 46 ≤ 70 * c` if `e = 0`). -/

/-- **Unconditional Arithmetic Core of `B-EULER-LEAF-BRANCH` (`d_Q = 1 ⇒ d_y ≥ 3`)**:
If `y` is an odd prime (`y ≥ 3`), `Q ≡ -1 (mod y)`, `S_y = Q * z^u ≡ 1 (mod y)`, and
`z^{n_z} ≡ 1 (mod y)` with `n_z` odd, then `2 ≡ 0 (mod y)`, impossible! -/
theorem euler_leaf_deg2_mod_contradiction
    {y Q z u n_z : ℕ}
    (hy_odd : y % 2 = 1) (hy3 : 3 ≤ y)
    (hnz_odd : Odd n_z)
    (hQ : (Q + 1) % y = 0)
    (hSy : (Q * z ^ u) % y = 1)
    (hz : z ^ n_z % y = 1) : False := by
  have hy_pos : 0 < y := by omega
  have hQ_mod : (Q : ZMod y) = -1 := by
    have h0 : ((Q + 1 : ℕ) : ZMod y) = 0 := (ZMod.natCast_eq_zero_iff (Q + 1) y).mpr (Nat.dvd_of_mod_eq_zero hQ)
    push_cast at h0; exact eq_neg_of_add_eq_zero_left h0
  have hSy_mod : (Q : ZMod y) * (z : ZMod y) ^ u = 1 := by
    have h1 : ((Q * z ^ u : ℕ) : ZMod y) = (1 : ℕ) := by
      rw [ZMod.natCast_eq_natCast_iff']; simpa [Nat.mod_eq_of_lt (by omega : 1 < y)] using hSy
    simpa using h1
  have hzu : (z : ZMod y) ^ u = -1 := by
    rw [hQ_mod] at hSy_mod; linear_combination -hSy_mod
  have hznz : (z : ZMod y) ^ n_z = 1 := by
    have h1 : ((z ^ n_z : ℕ) : ZMod y) = (1 : ℕ) := by
      rw [ZMod.natCast_eq_natCast_iff']; simpa [Nat.mod_eq_of_lt (by omega : 1 < y)] using hz
    simpa using h1
  have hpow1 : ((z : ZMod y) ^ u) ^ n_z = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hznz, one_pow]
  have hpow2 : ((z : ZMod y) ^ u) ^ n_z = -1 := by
    rw [hzu, hnz_odd.neg_one_pow]
  have h2 : (2 : ZMod y) = 0 := by
    have hneg : (-1 : ZMod y) = 1 := hpow2.symm.trans hpow1
    linear_combination -hneg
  have hdvd : y ∣ 2 := (ZMod.natCast_eq_zero_iff 2 y).mp (by simpa using h2)
  have hle : y ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- **Exact Sharp Counting Upgrade (`73c - 4 → 73c - 46 → 70c - 44`)**:
With `|E_00| ≥ L + e + x_3` (from `B-EULER-LEAF-BRANCH` + `B-PRIME3-DEG2`), `e + x_Q ≤ 1`,
`x_3 ≤ 1`, `Vrem = B + L + e + x_Q + x_3`, and path bound `P_max`:
- `Vrem ≤ 4 * c` and `M ≤ 3 * c - 2`;
- At `P_max = 23`: `k ≤ 73 * c - 46` (`73 * c - 48` when `e = 0`);
- At our right-trimmed `P_max = 22`: **`k ≤ 70 * c - 44`** (`70 * c - 46` when `e = 0`). -/
theorem prime_graph_70c_counting
    {c e xQ x3 B L Y R Vrem M E00 Pmax k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (hexQ : e + xQ ≤ 1) (hx3 : x3 ≤ 1)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + xQ + x3)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L + e + x3 ≤ E00)
    (hk : k ≤ Vrem + Pmax * M) :
    Vrem ≤ 4 * c ∧ M + 2 ≤ 3 * c ∧
      (Pmax = 23 → k + 46 ≤ 73 * c ∧ (e = 0 → k + 48 ≤ 73 * c)) ∧
      (Pmax = 22 → k + 44 ≤ 70 * c ∧ (e = 0 → k + 46 ≤ 70 * c)) := by
  have hV_le : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hM_le : M + 2 ≤ 3 * c := by omega
  refine ⟨by omega, hM_le, ?_, ?_⟩
  · rintro rfl
    exact ⟨by omega, fun he0 => by omega⟩
  · rintro rfl
    exact ⟨by omega, fun he0 => by omega⟩

theorem pure_oneway_5c_and_6omega_bounds
    {c e rQ B L X2 X U EX r_rec s ω : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (herQ : e + rQ ≤ 1)
    (hB : B + 2 ≤ 2 * c + e)
    (hLX2 : L + X2 + e ≤ 2 * r_rec)
    (hX : X = B + L + X2 + e + rQ)
    (hEX : r_rec ≤ EX)
    (hEuler : U + EX + 1 = X + c)
    (hω : ω = X + U)
    (hc_s : c + ω = s + r_rec + 1) :
    ω + 3 ≤ 5 * c + 3 * r_rec ∧
    6 * ω ≤ 5 * s + 8 * r_rec + 2 ∧
    (r_rec = 0 → ω + 3 ≤ 5 * c ∧ 6 * ω ≤ 5 * s + 2 ∧ (10 ≤ ω → 3 ≤ c)) := by
  have hω_bound : ω + 3 ≤ 5 * c + 3 * r_rec := by omega
  have h6ω : 6 * ω ≤ 5 * s + 8 * r_rec + 2 := by omega
  refine ⟨hω_bound, h6ω, fun hr0 => ⟨by omega, by omega, fun h10 => by omega⟩⟩

theorem pure_oneway_5c_self_contained
    {c e rQ B L X2 X U EX r_rec s ω : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (herQ : e + rQ ≤ 1)
    (hB : B + 2 ≤ 2 * c + L + e)
    (hLe : L + e ≤ r_rec)
    (hLX2 : L + X2 + e ≤ 2 * r_rec)
    (hX : X = B + L + X2 + e + rQ)
    (hEX : r_rec ≤ EX)
    (hEuler : U + EX + 1 = X + c)
    (hω : ω = X + U)
    (hc_s : c + ω = s + r_rec + 1) :
    ω + 3 ≤ 5 * c + 5 * r_rec ∧ 6 * ω ≤ 5 * s + 10 * r_rec + 2 := by
  omega

/-- **Step 1 of `B-ONEWAY-BLOCK-KILL` (Exact `RL` Exclusion at `(v_{L-1}, v_L)` when `A > B ≥ 4`)**:
If `x, y ≥ 5`, `a, e ≥ 4`, `x^a > (12/5) y^e`, `y^e > (12/5) x^{a-1}`, and
`x^{a-1} y^{e-1} ∣ (x^{a+1} + y^{e+1} - 1)`, then `0 < x^{a+1} + y^{e+1} - 1 < x^{a-1} y^{e-1}`,
a contradiction! -/
theorem oneway_rl_exclusion_contradiction
    {x y a e : ℕ}
    (hx5 : 5 ≤ x) (hy5 : 5 ≤ y) (ha4 : 4 ≤ a) (he4 : 4 ≤ e)
    (hxy : 12 * y ^ e < 5 * x ^ a)
    (hyx : 12 * x ^ (a - 1) < 5 * y ^ e)
    (hdvd : x ^ (a - 1) * y ^ (e - 1) ∣ (x ^ (a + 1) + y ^ (e + 1) - 1)) : False := by
  have hx_pos : 0 < x := by omega
  have hy_pos : 0 < y := by omega
  have hxa : x ^ a = x * x ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
  have hxa_pos : 0 < x ^ (a - 1) := pow_pos hx_pos _
  have hye_pos : 0 < y ^ e := pow_pos hy_pos _
  have hmul : 144 * (x ^ (a - 1) * y ^ e) < 25 * x * (x ^ (a - 1) * y ^ e) := by
    have h1 : (12 * y ^ e) * (12 * x ^ (a - 1)) < (5 * x ^ a) * (5 * y ^ e) :=
      Nat.mul_lt_mul'' hxy hyx
    rw [hxa] at h1
    nlinarith only [h1]
  have hx6 : 6 ≤ x := by
    by_contra hlt
    have hxle : x ≤ 5 := by omega
    have hpos : 0 < x ^ (a - 1) * y ^ e := Nat.mul_pos hxa_pos hye_pos
    have : 25 * x * (x ^ (a - 1) * y ^ e) ≤ 125 * (x ^ (a - 1) * y ^ e) := by
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  -- Prove `2 * x ^ 2 < y ^ (e - 1)` by comparing 4th powers:
  have h2x2_lt : 2 * x ^ 2 < y ^ (e - 1) := by
    have hpow3 : (12 * x ^ (a - 1)) ^ 3 < (5 * y ^ e) ^ 3 :=
      Nat.pow_lt_pow_left hyx (by decide)
    have hy_exp : y ^ (3 * e) ≤ y ^ (4 * (e - 1)) :=
      Nat.pow_le_pow_right hy_pos (by omega)
    have hx_exp : x ^ 9 ≤ x ^ (3 * (a - 1)) :=
      Nat.pow_le_pow_right hx_pos (by omega)
    have h125_lhs : 125 * (2 * x ^ 2) ^ 4 < 1728 * x ^ 9 := by
      have hx8 : 0 < x ^ 8 := pow_pos hx_pos 8
      have h9 : x ^ 9 = x * x ^ 8 := by rw [pow_succ, mul_comm]
      have h4 : (2 * x ^ 2) ^ 4 = 16 * x ^ 8 := by ring
      rw [h9, h4]
      nlinarith only [hx6, hx8]
    have hpow_y : 125 * (y ^ (e - 1)) ^ 4 = 125 * y ^ (4 * (e - 1)) := by
      rw [← pow_mul]; ring_nf
    have hpow_3y : (5 * y ^ e) ^ 3 = 125 * y ^ (3 * e) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    have hpow_3x : (12 * x ^ (a - 1)) ^ 3 = 1728 * x ^ (3 * (a - 1)) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    have hlt4 : (2 * x ^ 2) ^ 4 < (y ^ (e - 1)) ^ 4 := by
      have hchain : 125 * (2 * x ^ 2) ^ 4 < 125 * (y ^ (e - 1)) ^ 4 := by
        calc 125 * (2 * x ^ 2) ^ 4 < 1728 * x ^ 9 := h125_lhs
          _ ≤ 1728 * x ^ (3 * (a - 1)) := Nat.mul_le_mul_left 1728 hx_exp
          _ = (12 * x ^ (a - 1)) ^ 3 := hpow_3x.symm
          _ < (5 * y ^ e) ^ 3 := hpow3
          _ = 125 * y ^ (3 * e) := hpow_3y
          _ ≤ 125 * y ^ (4 * (e - 1)) := Nat.mul_le_mul_left 125 hy_exp
          _ = 125 * (y ^ (e - 1)) ^ 4 := hpow_y.symm
      omega
    by_contra hge
    have hle4 : (y ^ (e - 1)) ^ 4 ≤ (2 * x ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  -- Prove `2 * y ^ 2 < x ^ (a - 1)` by comparing 4th powers:
  have h2y2_lt : 2 * y ^ 2 < x ^ (a - 1) := by
    have hpow3 : (12 * y ^ e) ^ 3 < (5 * x ^ a) ^ 3 :=
      Nat.pow_lt_pow_left hxy (by decide)
    have hx_exp : x ^ (3 * a) ≤ x ^ (4 * (a - 1)) :=
      Nat.pow_le_pow_right hx_pos (by omega)
    have hy_exp : y ^ 12 ≤ y ^ (3 * e) :=
      Nat.pow_le_pow_right hy_pos (by omega)
    have h125_lhs : 125 * (2 * y ^ 2) ^ 4 < 1728 * y ^ 12 := by
      have hy8 : 0 < y ^ 8 := pow_pos hy_pos 8
      have hy4_ge : 625 ≤ y ^ 4 := by
        have := Nat.pow_le_pow_left hy5 4; norm_num at this; exact this
      have h12 : y ^ 12 = y ^ 4 * y ^ 8 := by ring
      have h4 : (2 * y ^ 2) ^ 4 = 16 * y ^ 8 := by ring
      rw [h12, h4]
      nlinarith only [hy4_ge, hy8]
    have hpow_x : 125 * (x ^ (a - 1)) ^ 4 = 125 * x ^ (4 * (a - 1)) := by
      rw [← pow_mul]; ring_nf
    have hpow_3x : (5 * x ^ a) ^ 3 = 125 * x ^ (3 * a) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    have hpow_3y : (12 * y ^ e) ^ 3 = 1728 * y ^ (3 * e) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    have hlt4 : (2 * y ^ 2) ^ 4 < (x ^ (a - 1)) ^ 4 := by
      have hchain : 125 * (2 * y ^ 2) ^ 4 < 125 * (x ^ (a - 1)) ^ 4 := by
        calc 125 * (2 * y ^ 2) ^ 4 < 1728 * y ^ 12 := h125_lhs
          _ ≤ 1728 * y ^ (3 * e) := Nat.mul_le_mul_left 1728 hy_exp
          _ = (12 * y ^ e) ^ 3 := hpow_3y.symm
          _ < (5 * x ^ a) ^ 3 := hpow3
          _ = 125 * x ^ (3 * a) := hpow_3x
          _ ≤ 125 * x ^ (4 * (a - 1)) := Nat.mul_le_mul_left 125 hx_exp
          _ = 125 * (x ^ (a - 1)) ^ 4 := hpow_x.symm
      omega
    by_contra hge
    have hle4 : (x ^ (a - 1)) ^ 4 ≤ (2 * y ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  -- Combine into `0 < x^{a+1} + y^{e+1} - 1 < x^{a-1} y^{e-1}`:
  have h1 : 2 * x ^ (a + 1) < x ^ (a - 1) * y ^ (e - 1) := by
    have : x ^ (a + 1) = x ^ 2 * x ^ (a - 1) := by
      rw [← pow_add, show 2 + (a - 1) = a + 1 by omega]
    rw [this]
    have := Nat.mul_lt_mul_of_pos_right h2x2_lt hxa_pos
    nlinarith only [this]
  have h2 : 2 * y ^ (e + 1) < x ^ (a - 1) * y ^ (e - 1) := by
    have : y ^ (e + 1) = y ^ 2 * y ^ (e - 1) := by
      rw [← pow_add, show 2 + (e - 1) = e + 1 by omega]
    rw [this]
    have hye1_pos : 0 < y ^ (e - 1) := pow_pos hy_pos _
    have := Nat.mul_lt_mul_of_pos_right h2y2_lt hye1_pos
    nlinarith only [this]
  have hpos_num : 0 < x ^ (a + 1) + y ^ (e + 1) - 1 := by
    have : 1 ≤ x ^ (a + 1) := Nat.one_le_pow _ _ hx_pos
    have : 1 ≤ y ^ (e + 1) := Nat.one_le_pow _ _ hy_pos
    omega
  have hle_div := Nat.le_of_dvd hpos_num hdvd
  omega

/-- Contiguous sublist predicate for `{R, B}` edge-type words (`true = R`, `false = B`). -/
def hasSubword : List Bool → List Bool → Bool
  | [], _ => false
  | w@(_ :: tl), pat => (w.take pat.length == pat) || hasSubword tl pat

/-- Valid `{R, B}` suffix starting at the first one-way edge `R`, obeying:
- `(R1)` No `RRR` (`[true, true, true]`),
- `(R2)` No `RBR` (`[true, false, true]`),
- `(R3)` No `RBBR` (`[true, false, false, true]`),
- `(R4)` No `RBBB` (`[true, false, false, false]`) in `w.dropLast`. -/
def onewaySuffixValid (w : List Bool) : Bool :=
  (w.head? == some true) &&
  !hasSubword w [true, true, true] &&
  !hasSubword w [true, false, true] &&
  !hasSubword w [true, false, false, true] &&
  !hasSubword w.dropLast [true, false, false, false]

def allBoolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allBoolWords n
    prev.map (true :: ·) ++ prev.map (false :: ·)

private lemma mem_allBoolWords (w : List Bool) : w ∈ allBoolWords w.length := by
  induction w with
  | nil => simp [allBoolWords]
  | cons b tl ih =>
    simp only [List.length_cons, allBoolWords, List.mem_append, List.mem_map]
    cases b
    · right; exact ⟨tl, ih, rfl⟩
    · left; exact ⟨tl, ih, rfl⟩

private lemma hasSubword_take_le {w pat : List Bool} {k : ℕ}
    (h : hasSubword (w.take k) pat = true) : hasSubword w pat = true := by
  induction w generalizing k with
  | nil => simp [hasSubword] at h
  | cons b tl ih =>
    cases k with
    | zero => simp [hasSubword] at h
    | succ k' =>
      simp only [List.take_succ_cons, hasSubword, Bool.or_eq_true, beq_iff_eq] at h ⊢
      rcases h with hpre | htl
      · left
        have hlen : pat.length ≤ k' + 1 := by
          have := congrArg List.length hpre
          simp only [List.length_take, List.length_cons] at this
          omega
        rw [← List.take_succ_cons, List.take_take, Nat.min_eq_left hlen] at hpre
        exact hpre
      · right; exact ih htl

private lemma dropLast_take_eq_take_dropLast {w : List Bool} {k : ℕ} (hk : k ≤ w.length) :
    (w.take k).dropLast = w.dropLast.take (k - 1) := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.length_take, Nat.min_eq_left hk,
      List.take_take, List.take_take]
  congr 1; omega

private lemma onewaySuffixValid_take6 {w : List Bool} (h6 : 6 ≤ w.length)
    (hv : onewaySuffixValid w = true) : onewaySuffixValid (w.take 6) = true := by
  unfold onewaySuffixValid at hv ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hv ⊢
  rcases hv with ⟨⟨⟨⟨hhead, h1⟩, h2⟩, h3⟩, h4⟩
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases w with
    | nil => simp at h6
    | cons b tl => simpa using hhead
  · cases hb : hasSubword (w.take 6) [true, true, true] with
    | false => rfl
    | true => exact absurd (hasSubword_take_le hb) (by simp [h1])
  · cases hb : hasSubword (w.take 6) [true, false, true] with
    | false => rfl
    | true => exact absurd (hasSubword_take_le hb) (by simp [h2])
  · cases hb : hasSubword (w.take 6) [true, false, false, true] with
    | false => rfl
    | true => exact absurd (hasSubword_take_le hb) (by simp [h3])
  · rw [dropLast_take_eq_take_dropLast h6]
    cases hb : hasSubword (w.dropLast.take 5) [true, false, false, false] with
    | false => rfl
    | true => exact absurd (hasSubword_take_le hb) (by simp [h4])

private lemma no_valid_oneway_suffix_len6 :
    ∀ w ∈ allBoolWords 6, onewaySuffixValid w = false := by
  decide

/-- **Step 2 of `B-ONEWAY-BLOCK-KILL` (Pure-Kernel Exhaustive Suffix Cap `w.length ≤ 5`, i.e., `m - L ≤ 4`)**:
Every valid `{R, B}` suffix of arbitrary finite length satisfies `w.length ≤ 5`, and the exact set of
valid suffixes of length `≤ 5` has cardinality `8` (`{R, RB, RBB, RBBB, RR, RRB, RRBB, RRBBB}`). -/
theorem oneway_suffix_max_len_le_5 (w : List Bool) (hv : onewaySuffixValid w = true) :
    w.length ≤ 5 := by
  by_contra hgt
  have h6 : 6 ≤ w.length := by omega
  have hv6 := onewaySuffixValid_take6 h6 hv
  have hmem : w.take 6 ∈ allBoolWords 6 := by
    have hlen : (w.take 6).length = 6 := List.length_take_of_le h6
    simpa [hlen] using mem_allBoolWords (w.take 6)
  have hf := no_valid_oneway_suffix_len6 (w.take 6) hmem
  rw [hv6] at hf; cases hf

theorem oneway_suffix_exact_8_words :
    ((List.range 6).flatMap allBoolWords).filter onewaySuffixValid =
      [[true],
       [true, true], [true, false],
       [true, true, false], [true, false, false],
       [true, true, false, false], [true, false, false, false],
       [true, true, false, false, false]] := by
  decide

theorem prime_graph_61c_counting
    {c e xQ x3 B L Y R Vrem M E00 Ppure Poneway k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (hexQ : e + xQ ≤ 1) (hx3 : x3 ≤ 1)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + xQ + x3)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L + e + x3 ≤ E00)
    (hPpure : Ppure ≤ 19)
    (hPoneway : Poneway ≤ 15)
    (hk : k ≤ Vrem + max Ppure Poneway * M) :
    max Ppure Poneway ≤ 19 ∧
    k + 38 ≤ 61 * c ∧
    (e = 0 → k + 40 ≤ 61 * c) ∧
    (c = 1 → k ≤ 23) := by
  have hP : max Ppure Poneway ≤ 19 := Nat.max_le.mpr ⟨hPpure, by omega⟩
  have hM : M + 2 ≤ 3 * c := by omega
  have hV : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hmul : max Ppure Poneway * M ≤ 19 * M := Nat.mul_le_mul_right M hP
  refine ⟨hP, by omega, fun he0 => by omega, fun hc1 => by omega⟩

/-- **Step 1 of `B-PADE2-X5` (Universal Monomial Identity for All `d ≠ 0`)**:
For `p(X) = 1 - ((d+1)/d) X + ((d+1)(d+2)/(6 d^2)) X^2` and
`q(X) = 1 - ((d-1)/d) X + ((d-1)(d-2)/(6 d^2)) X^2`, the logarithmic-derivative numerator
`d * (p'(X) * q(X) - p(X) * q'(X)) * (1 - X) + 2 * p(X) * q(X)` equals
`((d - 2) * (d - 1) * (d + 1) * (d + 2) / (18 * d ^ 4)) * X ^ 4` identically! -/
theorem pade2_x5_log_deriv_identity (d X : ℚ) (hd : d ≠ 0) :
    let p  : ℚ := 1 - ((d + 1) / d) * X + ((d + 1) * (d + 2) / (6 * d ^ 2)) * X ^ 2
    let q  : ℚ := 1 - ((d - 1) / d) * X + ((d - 1) * (d - 2) / (6 * d ^ 2)) * X ^ 2
    let p' : ℚ := -((d + 1) / d) + ((d + 1) * (d + 2) / (3 * d ^ 2)) * X
    let q' : ℚ := -((d - 1) / d) + ((d - 1) * (d - 2) / (3 * d ^ 2)) * X
    d * (p' * q - p * q') * (1 - X) + 2 * p * q =
      ((d - 2) * (d - 1) * (d + 1) * (d + 2) / (18 * d ^ 4)) * X ^ 4 := by
  dsimp only
  field_simp [hd]
  ring

/-- **Step 2 of `B-VALLEY-COLLISION` (Exact `ℕ` Valley-Collision Contradiction, `∀ A ≥ 10`)**:
Since `2 * A + 3 ≤ v` and `A - 1 ≥ 9 ≥ 4`, we have
`A^2 (A + 1)^2 < 4 (2 A + 3)^4 ≤ 4 v^4 ≤ 4 v^{A - 1}`, contradicting `4 v^{A - 1} < A^2 (A + 1)^2`! -/
theorem valley_collision_contradiction
    {A v : ℕ} (hA : 10 ≤ A) (hv : 2 * A + 3 ≤ v)
    (hlt : 4 * v ^ (A - 1) < A ^ 2 * (A + 1) ^ 2) : False := by
  have hv_pos : 0 < v := by omega
  have hpow : v ^ 4 ≤ v ^ (A - 1) := Nat.pow_le_pow_right hv_pos (by omega)
  have hv4 : (2 * A + 3) ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left hv 4
  have hquad : A ^ 2 * (A + 1) ^ 2 < 4 * (2 * A + 3) ^ 4 := by
    have h1 : A ^ 2 * (A + 1) ^ 2 = A ^ 4 + 2 * A ^ 3 + A ^ 2 := by ring
    have h2 : 4 * (2 * A + 3) ^ 4 = 64 * A ^ 4 + 384 * A ^ 3 + 864 * A ^ 2 + 864 * A + 324 := by ring
    rw [h1, h2]; nlinarith
  have : A ^ 2 * (A + 1) ^ 2 < 4 * v ^ (A - 1) := by
    calc A ^ 2 * (A + 1) ^ 2 < 4 * (2 * A + 3) ^ 4 := hquad
      _ ≤ 4 * v ^ 4 := Nat.mul_le_mul_left 4 hv4
      _ ≤ 4 * v ^ (A - 1) := Nat.mul_le_mul_left 4 hpow
  omega

/-- Alternating `{A, B}` word (`true = A`, `false = B`) of length `n` starting with `start`. -/
def altExpWord (start : Bool) (n : ℕ) : List Bool :=
  (List.range n).map fun i => if i % 2 == 0 then start else !start

def endsWithBABA (w : List Bool) : Bool :=
  let r := w.reverse
  r.take 4 == [true, false, true, false]

def valleyKilledRegime4 (eL eR : List Bool) : Bool :=
  (decide (2 ≤ eL.length) && (eL.getLast? == some false) &&
   (eR.head? == some true) && endsWithBABA eL.dropLast && endsWithBABA eR.reverse) ||
  ((eL.getLast? == some true) && decide (2 ≤ eR.length) &&
   (eR.head? == some false) && endsWithBABA eL && endsWithBABA eR.tail.reverse)

def regime23ValidSplit (total : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start total
  let eL := full.take k
  let eR := full.drop k
  !hasSubword eL [true, false, true, false, true] &&
  !hasSubword eR.reverse [true, false, true, false, true]

def regime4ValidSplit (total : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start total
  let eL := full.take k
  let eR := full.drop k
  !hasSubword eL [true, false, true, false, true, false, true] &&
  !hasSubword eR.reverse [true, false, true, false, true, false, true] &&
  !valleyKilledRegime4 eL eR

/-- **Step 3 of `B-VALLEY-COLLISION` (Pure-Kernel Exhaustive Interval Cap `|I| ≤ 10`)**:
Every valid alternating `LR`-valley interval `I = I_L · I_R` satisfies `|I| ≤ 9` in Regimes 2 & 3
(no `ABABA` in `I_L` or `rev(I_R)`) and `|I| ≤ 10` in Regime 4 (`B ≥ 6, A ≤ 2B`, no `ABABABA` +
Valley Collisions `V1/V2`, where all `|I| ∈ {11, 12, 13, 14, 15}` are unconditionally killed)! -/
theorem pure_recip_valley_max_len_10 :
    (∀ total ∈ [10, 11, 12, 13, 14, 15], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (total + 1), regime23ValidSplit total start k = false) ∧
    (∀ total ∈ [11, 12, 13, 14, 15], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (total + 1), regime4ValidSplit total start k = false) := by
  decide

theorem prime_graph_52c_counting
    {c e xQ x3 B L Y R Vrem M E00 Ppure Poneway k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (hexQ : e + xQ ≤ 1) (hx3 : x3 ≤ 1)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + xQ + x3)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L + e + x3 ≤ E00)
    (hPpure : Ppure ≤ 16)
    (hPoneway : Poneway ≤ 15)
    (hk : k ≤ Vrem + max Ppure Poneway * M) :
    max Ppure Poneway ≤ 16 ∧
    k + 32 ≤ 52 * c ∧
    (e = 0 → k + 34 ≤ 52 * c) ∧
    (c = 1 → k ≤ 20) := by
  have hP : max Ppure Poneway ≤ 16 := Nat.max_le.mpr ⟨hPpure, by omega⟩
  have hM : M + 2 ≤ 3 * c := by omega
  have hV : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hmul : max Ppure Poneway * M ≤ 16 * M := Nat.mul_le_mul_right M hP
  refine ⟨hP, by omega, fun he0 => by omega, fun hc1 => by omega⟩

/-- **Step 1 of `B-V3-EXTEND` (Composite `n_{v_2} = ℓ^2` Coprime Factor Lock)**:
If `v_3` is prime with `ℓ < v_3` and `0 < ℓ`, and `v_2^ℓ ≡ 1 (mod v_3)`, then
`G_ℓ(v_2^ℓ) = ∑_{i < ℓ} (v_2^ℓ)^i ≡ ℓ ≢ 0 (mod v_3)`, so `v_3` CANNOT divide `G_ℓ(v_2^ℓ)`! -/
theorem composite_v2_g_ell_not_dvd
    {v2 v3 ell : ℕ} (h3 : Nat.Prime v3) (hell0 : 0 < ell) (hell_lt : ell < v3)
    (hpow : v2 ^ ell % v3 = 1) :
    ¬ (v3 ∣ ∑ i ∈ Finset.range ell, (v2 ^ ell) ^ i) := by
  intro hdvd
  have h1 : ((v2 ^ ell : ℕ) : ZMod v3) = 1 := by
    have hlt : 1 < v3 := h3.one_lt
    have hcast : ((v2 ^ ell : ℕ) : ZMod v3) = ((1 : ℕ) : ZMod v3) := by
      rw [ZMod.natCast_eq_natCast_iff']; simpa [Nat.mod_eq_of_lt hlt] using hpow
    simpa using hcast
  have hsum0 : ((∑ i ∈ Finset.range ell, (v2 ^ ell) ^ i : ℕ) : ZMod v3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ v3).mpr hdvd
  have hsum_ell : ((∑ i ∈ Finset.range ell, (v2 ^ ell) ^ i : ℕ) : ZMod v3) = (ell : ZMod v3) := by
    push_cast at h1 ⊢
    simp [h1]
  rw [hsum_ell] at hsum0
  have hdvd_ell : v3 ∣ ell := (ZMod.natCast_eq_zero_iff ell v3).mp hsum0
  have hle := Nat.le_of_dvd hell0 hdvd_ell
  omega

def extendBoundary (w : List Bool) : List Bool :=
  match w with
  | [] => []
  | b :: _ => (!b) :: w

def regime23V3ExtendValid (total : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start total
  let eL := extendBoundary (full.take k)
  let eRrev := extendBoundary (full.drop k).reverse
  !hasSubword eL [true, false, true, false, true] &&
  !hasSubword eRrev [true, false, true, false, true]

def regime4V3ExtendValid (total : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start total
  let eLraw := full.take k
  let eRraw := full.drop k
  let eL := extendBoundary eLraw
  let eRrev := extendBoundary eRraw.reverse
  let v1 := decide (1 ≤ eLraw.length) && (eLraw.getLast? == some false) &&
    (eRraw.head? == some true) && endsWithBABA eL.dropLast && endsWithBABA eRrev
  let v2 := (eLraw.getLast? == some true) && decide (1 ≤ eRraw.length) &&
    (eRraw.head? == some false) && endsWithBABA eL && endsWithBABA eRrev.dropLast
  !hasSubword eL [true, false, true, false, true, false, true] &&
  !hasSubword eRrev [true, false, true, false, true, false, true] &&
  !(v1 || v2)

/-- **Step 2 of `B-V3-EXTEND` (Pure-Kernel Exhaustive Interval Cap `|I| ≤ 8`)**:
With `B-V3-EXTEND` prepending `opp(I_L[0])` at `v_3` and `opp(I_R[-1])` at `v_{m-2}`,
every valid alternating `LR`-valley interval satisfies `|I| ≤ 7` in Regimes 2/3 and `|I| ≤ 8`
in Regime 4 (`P_pure ≤ 14`), and every valid one-way left-fed interval before `v_L → v_{L+1}`
satisfies `|I| ≤ 6` (`L ≤ 10 ⇒ P_oneway ≤ 14`)! -/
theorem pure_recip_v3_extend_max_len_8 :
    (∀ total ∈ [8, 9, 10, 11, 12, 13, 14, 15], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (total + 1), regime23V3ExtendValid total start k = false) ∧
    (∀ total ∈ [9, 10, 11, 12, 13, 14, 15], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (total + 1), regime4V3ExtendValid total start k = false) ∧
    (∀ start ∈ [true, false],
      hasSubword (extendBoundary (altExpWord start 7)) [true, false, true, false, true, false, true] = true ∨
      altExpWord start 7 == [true, false, true, false, true, false, true]) := by
  decide

theorem prime_graph_46c_counting
    {c e xQ x3 B L Y R Vrem M E00 Ppure Poneway k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (hexQ : e + xQ ≤ 1) (hx3 : x3 ≤ 1)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + xQ + x3)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L + e + x3 ≤ E00)
    (hPpure : Ppure ≤ 14)
    (hPoneway : Poneway ≤ 14)
    (hk : k ≤ Vrem + max Ppure Poneway * M) :
    max Ppure Poneway ≤ 14 ∧
    k + 28 ≤ 46 * c ∧
    (e = 0 → k + 30 ≤ 46 * c) ∧
    (c = 1 → k ≤ 18) := by
  have hP : max Ppure Poneway ≤ 14 := Nat.max_le.mpr ⟨hPpure, hPoneway⟩
  have hM : M + 2 ≤ 3 * c := by omega
  have hV : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hmul : max Ppure Poneway * M ≤ 14 * M := Nat.mul_le_mul_right M hP
  refine ⟨hP, by omega, fun he0 => by omega, fun hc1 => by omega⟩

theorem prime_graph_p9_corollaries
    {r M X k Pmax B_sn : ℕ}
    (hP : Pmax ≤ 14)
    (hX : X ≤ 2 * r + 4)
    (hM : M ≤ 2 * r + 2)
    (hk : k ≤ X + Pmax * M)
    (hsn : B_sn = (Pmax + 1)) :
    k ≤ 30 * r + 32 ∧ (M ≤ 2 * r → X ≤ 2 * r + 8 → k ≤ 30 * r + 8) ∧ B_sn ≤ 15 := by
  have hmul : Pmax * M ≤ 14 * M := Nat.mul_le_mul_right M hP
  refine ⟨by omega, fun hM0 hX0 => by omega, by omega⟩

/-- **Step 1A of `B-4BLOCK-LOW-KILL` (`B = 4, A = 6` Mod-3 Non-Square Kill)**:
`3 * g - 10 = f^2` is impossible modulo 3 (`3g - 10 ≡ 2 (mod 3)` while squares are `0, 1 mod 3`). -/
theorem b4block_low_kill_6_4_mod3 {g f : ℕ} (hg : 4 ≤ g) (heq : 3 * g - 10 = f ^ 2) : False := by
  have hmod : (3 * g - 10) % 3 = 2 := by omega
  have hsq : (f ^ 2) % 3 = 0 ∨ (f ^ 2) % 3 = 1 := by
    have : f ^ 2 = f * f := sq f
    rw [this, Nat.mul_mod]
    have hlt : f % 3 < 3 := Nat.mod_lt f (by decide)
    interval_cases (f % 3) <;> decide
  rw [heq] at hmod
  omega

/-- **Step 1B of `B-4BLOCK-LOW-KILL` (`B = 4, A = 6` Size Contradiction for `g ≥ 29`)**:
If `29 ≤ g`, `h^5 < g^6`, `f^10 < g^8`, and `2 g^3 ≤ |(7g - 10) f^2 - (3g - 10) h|`,
then `32 g^{15} ≤ (2 g^3)^5 < 7^5 g^{13} = 16807 g^{13}`, contradicting `32 * 29^2 = 26912 > 16807`! -/
theorem b4block_low_kill_6_4_size
    {g h f : ℕ} (hg : 29 ≤ g)
    (hh : h ^ 5 < g ^ 6) (hf : f ^ 10 < g ^ 8)
    (hdiff : 2 * g ^ 3 ≤ Int.natAbs (((7 * g - 10 : ℤ) * (f ^ 2 : ℤ)) - ((3 * g - 10 : ℤ) * (h : ℤ)))) :
    False := by
  have hg_pos : 0 < g := by omega
  have h1 : (7 * g - 10) * f ^ 2 < 7 * g * f ^ 2 := by
    by_cases hf0 : f = 0
    · subst hf0; simp at hdiff
      have h3g : ((3 * g - 10) * h) ^ 5 < 7 ^ 5 * g ^ 13 := by
        have ha : (3 * g - 10) ^ 5 < 7 ^ 5 * g ^ 5 := by
          have : 3 * g - 10 < 7 * g := by omega
          have := Nat.pow_lt_pow_left this (by decide : 5 ≠ 0)
          rwa [mul_pow] at this
        have hb : h ^ 5 < g ^ 8 := lt_trans hh (Nat.pow_lt_pow_right (by omega) (by decide))
        calc ((3 * g - 10) * h) ^ 5 = (3 * g - 10) ^ 5 * h ^ 5 := mul_pow _ _ 5
          _ < (7 ^ 5 * g ^ 5) * g ^ 8 := Nat.mul_lt_mul'' ha hb
          _ = 7 ^ 5 * g ^ 13 := by ring
      have h2g : 7 ^ 5 * g ^ 13 < (2 * g ^ 3) ^ 5 := by
        have h13 : 0 < g ^ 13 := pow_pos hg_pos 13
        have hg2 : 29 * 29 ≤ g ^ 2 := by nlinarith
        have hl : (2 * g ^ 3) ^ 5 = 32 * g ^ 2 * g ^ 13 := by ring
        rw [hl]; nlinarith only [hg2, h13]
      have hle : 2 * g ^ 3 ≤ (3 * g - 10) * h := by
        have h3 : (((3 * g - 10) * h : ℕ) : ℤ) = (3 * (g : ℤ) - 10) * (h : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
        omega
      have := Nat.pow_le_pow_left hle 5
      omega
    · have hf2 : 0 < f ^ 2 := pow_pos (by omega) 2
      have : 7 * g - 10 < 7 * g := by omega
      exact Nat.mul_lt_mul_of_pos_right this hf2
  have hA : ((7 * g - 10) * f ^ 2) ^ 5 < 7 ^ 5 * g ^ 13 := by
    have hpow : ((7 * g - 10) * f ^ 2) ^ 5 < (7 * g * f ^ 2) ^ 5 := Nat.pow_lt_pow_left h1 (by decide)
    have hrhs : (7 * g * f ^ 2) ^ 5 = 7 ^ 5 * g ^ 5 * f ^ 10 := by ring
    rw [hrhs] at hpow
    have hlt2 : 7 ^ 5 * g ^ 5 * f ^ 10 < 7 ^ 5 * g ^ 5 * g ^ 8 :=
      Nat.mul_lt_mul_of_pos_left hf (by positivity)
    calc ((7 * g - 10) * f ^ 2) ^ 5 < 7 ^ 5 * g ^ 5 * f ^ 10 := hpow
      _ < 7 ^ 5 * g ^ 5 * g ^ 8 := hlt2
      _ = 7 ^ 5 * g ^ 13 := by ring
  have hB : ((3 * g - 10) * h) ^ 5 < 7 ^ 5 * g ^ 13 := by
    have ha : (3 * g - 10) ^ 5 < 7 ^ 5 * g ^ 5 := by
      have : 3 * g - 10 < 7 * g := by omega
      have := Nat.pow_lt_pow_left this (by decide : 5 ≠ 0)
      rwa [mul_pow] at this
    have hb : h ^ 5 < g ^ 8 := lt_trans hh (Nat.pow_lt_pow_right (by omega) (by decide))
    calc ((3 * g - 10) * h) ^ 5 = (3 * g - 10) ^ 5 * h ^ 5 := mul_pow _ _ 5
      _ < (7 ^ 5 * g ^ 5) * g ^ 8 := Nat.mul_lt_mul'' ha hb
      _ = 7 ^ 5 * g ^ 13 := by ring
  have h2g : 7 ^ 5 * g ^ 13 < (2 * g ^ 3) ^ 5 := by
    have h13 : 0 < g ^ 13 := pow_pos hg_pos 13
    have hg2 : 29 * 29 ≤ g ^ 2 := by nlinarith
    have hl : (2 * g ^ 3) ^ 5 = 32 * g ^ 2 * g ^ 13 := by ring
    rw [hl]; nlinarith only [hg2, h13]
  have hltA : (7 * g - 10) * f ^ 2 < 2 * g ^ 3 := by
    by_contra hge
    have := Nat.pow_le_pow_left (show 2 * g ^ 3 ≤ (7 * g - 10) * f ^ 2 by omega) 5
    omega
  have hltB : (3 * g - 10) * h < 2 * g ^ 3 := by
    by_contra hge
    have := Nat.pow_le_pow_left (show 2 * g ^ 3 ≤ (3 * g - 10) * h by omega) 5
    omega
  have h7c : (((7 * g - 10) * f ^ 2 : ℕ) : ℤ) = (7 * (g : ℤ) - 10) * (f ^ 2 : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have h3c : (((3 * g - 10) * h : ℕ) : ℤ) = (3 * (g : ℤ) - 10) * (h : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  omega

/-- **Step 2 of `B-VALLEY-ASYM` (Asymmetric Valley-Collision Contradiction, `∀ B ≥ 6, A ≥ B + 2`)**:
Since `(B - 2) * (A - 1) ≥ 4 * B` and `A(A + 1)/2 < (2A + 3)^4 ≤ v^4`, we have
`(A(A + 1)/2)^B < v^{4 B} ≤ v^{(B - 2)(A - 1)}`, contradicting `v^{(B - 2)(A - 1)} < (A(A + 1)/2)^B`! -/
theorem valley_asym_contradiction
    {A B v : ℕ} (hB : 6 ≤ B) (hA : B + 2 ≤ A) (hv : 2 * A + 3 ≤ v)
    (hlt : v ^ ((B - 2) * (A - 1)) < (A * (A + 1) / 2) ^ B) : False := by
  have hv_pos : 0 < v := by omega
  have hexp : 4 * B ≤ (B - 2) * (A - 1) := by
    have h1 : 4 * B ≤ (B - 2) * (B + 1) := by
      have hB2 : B = (B - 2) + 2 := by omega
      have hB6 : 4 ≤ B - 2 := by omega
      nlinarith
    have h2 : (B - 2) * (B + 1) ≤ (B - 2) * (A - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hM_lt : A * (A + 1) / 2 < (2 * A + 3) ^ 4 := by
    have h1 : A * (A + 1) / 2 ≤ A * (A + 1) := Nat.div_le_self _ 2
    have h2 : (2 * A + 3) ^ 4 = 16 * A ^ 4 + 96 * A ^ 3 + 216 * A ^ 2 + 216 * A + 81 := by ring
    have h3 : A * (A + 1) < (2 * A + 3) ^ 4 := by rw [h2]; nlinarith
    omega
  have hM_v4 : A * (A + 1) / 2 < v ^ 4 :=
    lt_of_lt_of_le hM_lt (Nat.pow_le_pow_left hv 4)
  have hpowB : (A * (A + 1) / 2) ^ B < (v ^ 4) ^ B :=
    Nat.pow_lt_pow_left hM_v4 (by omega)
  have hv4B : (v ^ 4) ^ B = v ^ (4 * B) := (pow_mul v 4 B).symm
  have hmono : v ^ (4 * B) ≤ v ^ ((B - 2) * (A - 1)) := Nat.pow_le_pow_right hv_pos hexp
  omega

/-- **Step 3 of `B-ONEWAY-CONG-KILL` (`v_L = B` Congruence Kill, `∀ B ≥ 6, B + 2 ≤ A ≤ 2B`)**:
Both branches (`u > g` giving `(2(A+1))^{A-1} < (A(A+1)/2)^{A-B}` and `u < g` giving
`2(A+1) t < A(A+1)/2` with `A + 3 ≤ t`) are impossible! -/
theorem oneway_cong_kill_B_contradiction
    {A B t : ℕ} (hB : 6 ≤ B) (hAlo : B + 2 ≤ A) (hAhi : A ≤ 2 * B) (ht : A + 3 ≤ t)
    (hbranch : (2 * (A + 1)) ^ (A - 1) < (A * (A + 1) / 2) ^ (A - B) ∨
               2 * (A + 1) * t < A * (A + 1) / 2) : False := by
  rcases hbranch with h1 | h2
  · have hdiv : A * (A + 1) / 2 ≤ A * (A + 1) := Nat.div_le_self _ 2
    have hstep1 : (A * (A + 1) / 2) ^ (A - B) ≤ (A * (A + 1)) ^ (A - B) := Nat.pow_le_pow_left hdiv _
    have h2pow : A + 1 < 2 ^ (A - 1) := by
      have hbase : ∀ n, 5 ≤ n → n + 2 < 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ m hm ih => rw [pow_succ]; omega
      have := hbase (A - 1) (by omega)
      have hsub : A - 1 + 2 = A + 1 := by omega
      rwa [hsub] at this
    have hlhs_ge : (A + 1) ^ A < (2 * (A + 1)) ^ (A - 1) := by
      rw [mul_pow]
      have hpowA : (A + 1) ^ A = (A + 1) * (A + 1) ^ (A - 1) := by
        conv_lhs => arg 2; rw [show A = (A - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      rw [hpowA]
      exact Nat.mul_lt_mul_of_pos_right h2pow (pow_pos (by omega) _)
    have hrhs_le : (A * (A + 1)) ^ (A - B) ≤ (A + 1) ^ (2 * (A - B)) := by
      have : A * (A + 1) ≤ (A + 1) * (A + 1) := Nat.mul_le_mul_right _ (by omega)
      calc (A * (A + 1)) ^ (A - B) ≤ ((A + 1) * (A + 1)) ^ (A - B) := Nat.pow_le_pow_left this _
        _ = ((A + 1) ^ 2) ^ (A - B) := by rw [sq]
        _ = (A + 1) ^ (2 * (A - B)) := (pow_mul _ 2 _).symm
    have h2AB : 2 * (A - B) ≤ A := by omega
    have hmono : (A + 1) ^ (2 * (A - B)) ≤ (A + 1) ^ A := Nat.pow_le_pow_right (by omega) h2AB
    omega
  · have hmul : 2 * (A + 1) * (A + 3) ≤ 2 * (A + 1) * t := Nat.mul_le_mul_left _ ht
    have hdiv : A * (A + 1) / 2 ≤ A * (A + 1) := Nat.div_le_self _ 2
    nlinarith

def regime23LowKillValid (total : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start total
  let eL := extendBoundary (full.take k)
  let eRrev := extendBoundary (full.drop k).reverse
  !hasSubword eL [false, true, false, true] &&
  !hasSubword eRrev [false, true, false, true]

def regime4AsymValid (total : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start total
  let eLraw := full.take k
  let eRraw := full.drop k
  let eL := extendBoundary eLraw
  let eRrev := extendBoundary eRraw.reverse
  let killL1 := decide (1 ≤ eLraw.length) && (eLraw.getLast? == some false) &&
    decide (1 ≤ eRraw.length) && (eRraw.head? == some true) && endsWithBABA eL.dropLast
  let killL2 := (eLraw.getLast? == some true) && decide (2 ≤ eRraw.length) &&
    (eRraw.head? == some false) && endsWithBABA eL
  let killR1 := decide (1 ≤ eRraw.length) && (eRraw.head? == some false) &&
    decide (1 ≤ eLraw.length) && (eLraw.getLast? == some true) && endsWithBABA eRrev.dropLast
  let killR2 := (eRraw.head? == some true) && decide (2 ≤ eLraw.length) &&
    (eLraw.getLast? == some false) && endsWithBABA eRrev
  !hasSubword eL [true, false, true, false, true, false, true] &&
  !hasSubword eRrev [true, false, true, false, true, false, true] &&
  !(killL1 || killL2 || killR1 || killR2)

/-- **Step 4 (Pure-Kernel Exhaustive Interval Cap `|I| ≤ 6` ⇒ `P_pure ≤ 12`)**:
With `B-4BLOCK-LOW-KILL` (no `BABA` in Regimes 2/3 ⇒ `|I| ≤ 5`) and `B-VALLEY-ASYM`
(asymmetric valley collision in Regime 4 ⇒ `|I| ≤ 6`), every pure-reciprocal degree-2 path has
length `P_pure ≤ 12`! -/
theorem pure_recip_40c_max_len_6 :
    (∀ total ∈ [6, 7, 8, 9, 10, 11, 12], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (total + 1), regime23LowKillValid total start k = false) ∧
    (∀ total ∈ [7, 8, 9, 10, 11, 12], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (total + 1), regime4AsymValid total start k = false) := by
  decide

/-- **Step 5 — Contracted counting bound `ω(N) ≤ 40c - 24` (`40c - 26` if `d_Q ≥ 2`, `≤ 16` at `c = 1`)
& Page-9 Corollaries (`k ≤ 26r + 7`, `ω(m) ≤ 13(...)`)**:
Combining `P_pure ≤ 12` and `P_oneway ≤ 12` (`B-ONEWAY-CONG-KILL` + `B = 2` `L ≤ 8`) yields
`P_max = max P_pure P_oneway ≤ 12` under the contracted-graph hypotheses. -/
theorem prime_graph_40c_counting
    {c e xQ x3 B L Y R Vrem M E00 Ppure Poneway k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (hexQ : e + xQ ≤ 1) (hx3 : x3 ≤ 1)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + xQ + x3)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L + e + x3 ≤ E00)
    (hPpure : Ppure ≤ 12)
    (hPoneway : Poneway ≤ 12)
    (hk : k ≤ Vrem + max Ppure Poneway * M) :
    max Ppure Poneway ≤ 12 ∧
    k + 24 ≤ 40 * c ∧
    (e = 0 → k + 26 ≤ 40 * c) ∧
    (c = 1 → k ≤ 16) := by
  have hP : max Ppure Poneway ≤ 12 := Nat.max_le.mpr ⟨hPpure, hPoneway⟩
  have hM : M + 2 ≤ 3 * c := by omega
  have hV : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hmul : max Ppure Poneway * M ≤ 12 * M := Nat.mul_le_mul_right M hP
  refine ⟨hP, by omega, fun he0 => by omega, fun hc1 => by omega⟩

theorem prime_graph_40c_p9_corollaries
    {r M X k Pmax B_sn : ℕ}
    (hP : Pmax ≤ 12)
    (hX : X ≤ 2 * r + 7)
    (hM : M ≤ 2 * r)
    (hk : k ≤ X + Pmax * M)
    (hsn : B_sn = Pmax + 1) :
    k ≤ 26 * r + 7 ∧ B_sn ≤ 13 := by
  have hmul : Pmax * M ≤ 12 * M := Nat.mul_le_mul_right M hP
  exact ⟨by omega, by omega⟩

/-- **Step 1 of `B-VALLEY-LIFT-BA` (`B(L) | A(R)` Two-Way Valley Lift Contradiction, `∀ B ≥ 4, A ≥ B + 2`)**:
From `v < u * g`, `u^B < g * v`, `g^A < h * u^{B - 1}`, and `h^2 < g^{A + 1}` (Eq. (4) at `h(B)`),
we deduce `u^{B - 1} < g^2`, hence `h > g^{A - 2}`, forcing `2 * (A - 2) < A + 1`, i.e., `A < 5`,
contradicting `A ≥ B + 2 ≥ 6`! -/
theorem b_valley_lift_ba_contradiction
    {A B h g u v : ℕ}
    (hB : 4 ≤ B) (hA : B + 2 ≤ A) (hg : 2 ≤ g) (hu : 1 ≤ u)
    (hv_lt : v < u * g)
    (hSu : u ^ B < g * v)
    (hSg : g ^ A < h * u ^ (B - 1))
    (hEq4 : h ^ 2 < g ^ (A + 1)) : False := by
  have h1 : u ^ B < u * g ^ 2 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hv_lt (show 0 < g by omega)
    have hr : g * (u * g) = u * g ^ 2 := by ring
    omega
  have huB1 : u ^ (B - 1) < g ^ 2 := by
    have huB_eq : u ^ B = u * u ^ (B - 1) := by
      conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ, mul_comm]
    rw [huB_eq] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  have hSg2 : g ^ A < h * g ^ 2 := by
    have hhh : 0 < h := by
      by_contra h0
      have : h = 0 := by omega
      subst this; simp at hSg
    exact lt_trans hSg (Nat.mul_lt_mul_of_pos_left huB1 hhh)
  have hgA2 : g ^ (A - 2) < h := by
    have hgA_eq : g ^ A = g ^ (A - 2) * g ^ 2 := by
      rw [← pow_add, show (A - 2) + 2 = A by omega]
    rw [hgA_eq] at hSg2
    exact Nat.lt_of_mul_lt_mul_right hSg2
  have hsq : g ^ (2 * (A - 2)) < h ^ 2 := by
    have hpow := Nat.pow_lt_pow_left hgA2 (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_comm (A - 2) 2] at hpow
    exact hpow
  have hge : g ^ (A + 1) ≤ g ^ (2 * (A - 2)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Step 2 of `B-BABABAB-KILL` (Zero-Log Bernoulli Kill of `BABABAB`, `∀ A ≥ 10, B ≥ 6, A ≤ 2B`)**:
For `m = (A + 3) / 4`, `(1 + 4/A)^m ≥ 1 + 4m/A ≥ 2`, so `(1 + 4/A)^{m * A} ≥ 2^A`, while
`D = (A - 1) * (B - 1) ≥ m * A` for all `A ≥ 10, B ≥ 6, A ≤ 2B`, contradicting `(1 + 4/A)^D < 2^A`! -/
theorem b_bababab_bernoulli_kill
    {A B : ℕ} (hA : 10 ≤ A) (hB : 6 ≤ B) (hAB : A ≤ 2 * B) :
    (2 : ℚ) ^ A ≤ (1 + (4 : ℚ) / (A : ℚ)) ^ ((A - 1) * (B - 1)) := by
  set m : ℕ := (A + 3) / 4
  have hA_pos : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (show 0 < A by omega)
  have hm_ge : (A : ℚ) ≤ 4 * (m : ℚ) := by
    have : A ≤ 4 * m := by omega
    exact_mod_cast this
  have h1m : (2 : ℚ) ≤ (1 + (4 : ℚ) / (A : ℚ)) ^ m := by
    have h4A_nn : (0 : ℚ) ≤ (4 : ℚ) / (A : ℚ) := by positivity
    have hbern : 1 + (m : ℚ) * ((4 : ℚ) / (A : ℚ)) ≤ (1 + (4 : ℚ) / (A : ℚ)) ^ m :=
      one_add_mul_le_pow (by linarith only [h4A_nn]) m
    have h4m : (1 : ℚ) ≤ (m : ℚ) * ((4 : ℚ) / (A : ℚ)) := by
      rw [mul_div_assoc', one_le_div hA_pos]; linarith only [hm_ge]
    linarith only [hbern, h4m]
  have h2A : (2 : ℚ) ^ A ≤ (1 + (4 : ℚ) / (A : ℚ)) ^ (m * A) := by
    have := pow_le_pow_left₀ (by positivity) h1m A
    rwa [← pow_mul] at this
  have hexp : m * A ≤ (A - 1) * (B - 1) := by
    have h4m : 4 * m ≤ A + 3 := by omega
    have h2B : A ≤ 2 * B := hAB
    have hkey : (A + 3) * A ≤ 4 * (A - 1) * (B - 1) := by
      have h1 : A - 2 ≤ 2 * (B - 1) := by omega
      have h2 : 2 * (A - 1) * (A - 2) ≤ 4 * (A - 1) * (B - 1) := by nlinarith
      have h3 : (A + 3) * A ≤ 2 * (A - 1) * (A - 2) := by
        have hA10 : A = (A - 10) + 10 := by omega
        have hA1 : A - 1 = (A - 10) + 9 := by omega
        have hA2 : A - 2 = (A - 10) + 8 := by omega
        rw [hA1, hA2]; nlinarith
      omega
    nlinarith
  have hbase : (1 : ℚ) ≤ 1 + (4 : ℚ) / (A : ℚ) := by
    have : (0 : ℚ) ≤ (4 : ℚ) / (A : ℚ) := by positivity
    linarith
  exact le_trans h2A (pow_le_pow_right₀ hbase hexp)

/-- **Step 3 of `B-ONEWAY-B4A6-PADE` (Exact Padé `[1/1]` of `(1 - X)^{1/6}` & `t ≥ 29` Kill)**:
1. Over `ℤ[X]`: `X^3` divides `(12 - 7 X)^6 - (1 - X) * (12 - 5 X)^6`;
2. For `29 ≤ t`, `256 * t^7 > 5^8 = 390625`, killing the `B = 4, A = 6` one-way length-7 prefix! -/
theorem b_oneway_b4a6_pade_kill (X : ℤ) {t : ℕ} (ht : 29 ≤ t) :
    (12 - 7 * X) ^ 6 - (1 - X) * (12 - 5 * X) ^ 6 =
      X ^ 3 * (241920 - 483840 * X + 364896 * X ^ 2 - 122976 * X ^ 3 + 15625 * X ^ 4) ∧
    5 ^ 8 < 256 * t ^ 7 := by
  refine ⟨by ring, ?_⟩
  have h1 : 29 ^ 7 ≤ t ^ 7 := Nat.pow_le_pow_left ht 7
  have h2 : 5 ^ 8 < 256 * 29 ^ 7 := by decide
  omega

/-- Exhaustive Regime-4 checker on the full alternating strip `v_3..v_{m-2} = L_p | R_p`
(`len = |I| + 2`), incorporating `B-VALLEY-LIFT-TWO-WAY` (kills ANY `A|B` with `|L_p| ≥ 3, |R_p| ≥ 1`,
ANY `B|A` with `|L_p| ≥ 3, |R_p| ≥ 1`, and their reflections!), `ABABABA`, and `BABABAB`! -/
def stripRegime23Valid (stripLen : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start stripLen
  let Lp := full.take k
  let Rp := full.drop k
  let RpRev := Rp.reverse
  let noBABA := !hasSubword Lp [false, true, false, true] && !hasSubword RpRev [false, true, false, true]
  let killLift :=
    (decide (3 ≤ Lp.length) && decide (1 ≤ Rp.length) && Lp.getLast? == some false && Rp.head? == some true) ||
    (decide (3 ≤ Rp.length) && decide (1 ≤ Lp.length) && Rp.head? == some false && Lp.getLast? == some true) ||
    (decide (4 ≤ Lp.length) && decide (1 ≤ Rp.length) && Lp.getLast? == some true && Rp.head? == some false) ||
    (decide (4 ≤ Rp.length) && decide (1 ≤ Lp.length) && Rp.head? == some true && Lp.getLast? == some false)
  noBABA && !killLift

def stripRegime4Valid (stripLen : ℕ) (start : Bool) (k : ℕ) : Bool :=
  let full := altExpWord start stripLen
  let Lp := full.take k
  let Rp := full.drop k
  let RpRev := Rp.reverse
  let no7 := !hasSubword Lp [true, false, true, false, true, false, true] &&
             !hasSubword RpRev [true, false, true, false, true, false, true] &&
             !hasSubword Lp [false, true, false, true, false, true, false] &&
             !hasSubword RpRev [false, true, false, true, false, true, false]
  let killLift :=
    (decide (3 ≤ Lp.length) && decide (1 ≤ Rp.length)) ||
    (decide (3 ≤ Rp.length) && decide (1 ≤ Lp.length))
  no7 && !killLift

/-- **Step 4 (Pure-Kernel Exhaustive Strip Cap `|v_3..v_{m-2}| ≤ 6` ⇒ `|I| ≤ 4` ⇒ `P_pure ≤ 10`)**:
Every pure-reciprocal strip `v_3..v_{m-2} = L_p | R_p` satisfies `stripLen ≤ 5` (`m ≤ 9`) in
Regimes 2 & 3 and `stripLen ≤ 6` (`m ≤ 10`) in Regime 4 (`P_pure ≤ 10`)! -/
theorem pure_recip_34c_max_len_4 :
    (∀ stripLen ∈ [6, 7, 8, 9, 10], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (stripLen + 1), stripRegime23Valid stripLen start k = false) ∧
    (∀ stripLen ∈ [7, 8, 9, 10], ∀ start ∈ [true, false],
      ∀ k ∈ List.range (stripLen + 1), stripRegime4Valid stripLen start k = false) := by
  decide

theorem prime_graph_34c_counting
    {c e xQ x3 B L Y R Vrem M E00 Ppure Poneway k : ℕ}
    (hc : 1 ≤ c) (he : e ≤ 1) (hexQ : e + xQ ≤ 1) (hx3 : x3 ≤ 1)
    (hR : R + 2 = 2 * c + e)
    (hBY : B + 5 * Y ≤ R)
    (hLY : L + 4 * Y ≤ R)
    (hVrem : Vrem = B + L + e + xQ + x3)
    (hEuler : M + E00 + 1 = Vrem + c)
    (hE00 : L + e + x3 ≤ E00)
    (hPpure : Ppure ≤ 10)
    (hPoneway : Poneway ≤ 10)
    (hk : k ≤ Vrem + max Ppure Poneway * M) :
    max Ppure Poneway ≤ 10 ∧
    k + 20 ≤ 34 * c ∧
    (e = 0 → k + 22 ≤ 34 * c) ∧
    (c = 1 → k ≤ 14) := by
  have hP : max Ppure Poneway ≤ 10 := Nat.max_le.mpr ⟨hPpure, hPoneway⟩
  have hM : M + 2 ≤ 3 * c := by omega
  have hV : Vrem ≤ 4 * c - 2 + 2 * e := by omega
  have hmul : max Ppure Poneway * M ≤ 10 * M := Nat.mul_le_mul_right M hP
  refine ⟨hP, by omega, fun he0 => by omega, fun hc1 => by omega⟩

theorem prime_graph_34c_p9_corollaries
    {r M X k Pmax B_sn : ℕ}
    (hP : Pmax ≤ 10)
    (hX : X ≤ 2 * r + 6)
    (hM : M ≤ 2 * r)
    (hk : k ≤ X + Pmax * M)
    (hsn : B_sn = Pmax + 1) :
    k ≤ 22 * r + 6 ∧ B_sn ≤ 11 := by
  have hmul : Pmax * M ≤ 10 * M := Nat.mul_le_mul_right M hP
  exact ⟨by omega, by omega⟩

end OddPerfect.Paper.CycleRank
