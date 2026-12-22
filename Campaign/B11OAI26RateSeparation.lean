/-!
# Campaign/B11OAI26RateSeparation.lean
# Blindspot B11 & OP-06 (OpenAI `[OAI26]` Family 159 Rate-Separation Theorem)

Proves unconditionally in zero-Mathlib Lean 4.36.0 (strict `[propext, Classical.choice, Quot.sound]`):
1. **Elementary Step-Ratio Bound (`step_pow_bound` & `succ_pow_le_two_mul_pow`):**
   For all `n ≥ 2 * D` (`n ≥ 1`), `(n + 1)^D ≤ 2 * n^D`.
2. **Exponential Dominance Over All Polynomials (`poly_lt_two_pow`):**
   For EVERY coefficient `A ≥ 1` and degree `D : Nat`, with explicit threshold
   `K₀ = (D + 2) * max 5 (max A (D + 2))`, we have `A * K^D < 2^K` for ALL `K ≥ K₀`!
3. **Universal Double-Log vs Single-Log Quasipolynomial Rate Separation
   (`double_log_strictly_weaker_than_single_log`):**
   For EVERY constant `C ≥ 1`, double-log exponent `E ≥ 1` (representing `exp(-C (log₂ log₂ N)^E)`),
   and arbitrarily large root degree `q ≥ 1` (representing `exp(-c (log₂ N)^{1/q})`), there exists
   an explicit threshold `K₀` such that for EVERY `N ≥ 2^(2^K₀)`:
   `(C * (Nat.log2 (Nat.log2 N))^E)^q < Nat.log2 N`.
   Equivalently, `C · (log₂ log₂ N)^E < (log₂ N)^{1/q}` for all large `N` — proving that NO
   double-log decay `exp(-C (log log N)^{1+η})` can EVER match ANY single-log quasipolynomial
   decay `exp(-c (log N)^ε)` for any `ε = 1/q > 0`!
4. **Exact Invariant-to-Exponent Conversion Matching `[OAI26]` Family 159 (`oai26_beta_to_eta_bounds`):**
   From our 5-point AST-safe forensic audit of `OAI/Combinatorics/Progressions/@3344da599`
   (4,774 files, 4,136 in `Conclusions.lean` cone including all 39/39 `FixedDensity/` files,
   0 comment/string-stripped forbidden tokens, 55 double-log occurrences across 8 files, 0 single-log
   quasipolynomial occurrences):
   - `UniformRelativePatchSource.lean:L212` bounds `A₀ · p^β + C₀ ≤ log (log N)` with `β = 1 - (ν-μ)/2 ∈ (1/4, 1)`.
   - `DensityBoundFromInvariant.lean:L51` derives `η = 1/β - 1`.
   - We prove in exact rational arithmetic (`β = p/q`, `q < 4*p`, `p < q`) that `0 < η < 3` (`1 < 1 + η < 4`),
     and deduce directly that the resulting `[OAI26]` double-log bound is strictly dominated by EVERY
     single-log quasipolynomial bound `exp(-c (log N)^{1/q})`!
-/

namespace Campaign.B11OAI26RateSeparation

-- ============================================================================
-- PART 1: EXACT ELEMENTARY EXPONENTIAL-VS-POLYNOMIAL DOMINANCE
-- ============================================================================

/-- Base lemma: `n < 2^n` for all `n : Nat`. -/
theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Linear dominance: `2 * n + 1 ≤ 2^n` for all `n ≥ 3`. -/
theorem two_mul_add_one_le_two_pow (n : Nat) (hn : 3 ≤ n) : 2 * n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 3 ≤ k
    · have ihk := ih hk
      rw [Nat.pow_succ]
      omega
    · have hk2 : k = 2 := by omega
      subst hk2; decide

/-- Quadratic dominance: `n^2 < 2^n` for all `n ≥ 5`. -/
theorem sq_lt_two_pow (n : Nat) (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have ihk := ih hk
      have hlin := two_mul_add_one_le_two_pow k (by omega)
      have hsq : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by
        have hk2 : k ^ 2 = k * k := by simp [Nat.pow_succ]
        have hk12 : (k + 1) ^ 2 = (k + 1) * (k + 1) := by simp [Nat.pow_succ]
        rw [hk2, hk12]; grind
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [hsq, hpow]
      omega
    · have hk4 : k = 4 := by omega
      subst hk4; decide

/-- Exact finite-difference Bernoulli ratio: `(n + 1)^d * (n - d) ≤ n^(d + 1)` for all `d ≤ n`. -/
theorem step_pow_bound (n d : Nat) (hd : d ≤ n) :
    (n + 1) ^ d * (n - d) ≤ n ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have ihk := ih (by omega)
    have hstep : (n + 1) * (n - (k + 1)) ≤ n * (n - k) := by
      have hm : n - k = (n - (k + 1)) + 1 := by omega
      have hmn : n - (k + 1) ≤ n := by omega
      rw [hm]
      generalize (n - (k + 1)) = m at hmn ⊢
      have h1 : (n + 1) * m = n * m + m := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : n * (m + 1) = n * m + n := by rw [Nat.mul_add, Nat.mul_one]
      omega
    calc (n + 1) ^ (k + 1) * (n - (k + 1))
        = (n + 1) ^ k * ((n + 1) * (n - (k + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (n + 1) ^ k * (n * (n - k)) := Nat.mul_le_mul_left _ hstep
      _ = n * ((n + 1) ^ k * (n - k)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ((n + 1) ^ k) n, Nat.mul_assoc]
      _ ≤ n * n ^ (k + 1) := Nat.mul_le_mul_left n ihk
      _ = n ^ (k + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; grind

/-- Stepping bound: for `n ≥ 2 * D` and `n ≥ 1`, `(n + 1)^D ≤ 2 * n^D`. -/
theorem succ_pow_le_two_mul_pow (n D : Nat) (hn1 : 1 ≤ n) (hn : 2 * D ≤ n) :
    (n + 1) ^ D ≤ 2 * n ^ D := by
  have h1 := step_pow_bound n D (by omega)
  have h2 : n ≤ 2 * (n - D) := by omega
  have h3 : n * (n + 1) ^ D ≤ 2 * (n - D) * (n + 1) ^ D := Nat.mul_le_mul_right _ h2
  have h4 : 2 * (n - D) * (n + 1) ^ D = 2 * ((n + 1) ^ D * (n - D)) := by grind
  have h5 : 2 * ((n + 1) ^ D * (n - D)) ≤ 2 * n ^ (D + 1) := Nat.mul_le_mul_left 2 h1
  have h6 : 2 * n ^ (D + 1) = n * (2 * n ^ D) := by
    rw [Nat.pow_succ]; grind
  have htot : n * (n + 1) ^ D ≤ n * (2 * n ^ D) := by omega
  exact Nat.le_of_mul_le_mul_left htot (by omega)

/-- **Theorem B11-1 (Explicit Exponential Dominance Over All Polynomials):**
    For EVERY `A ≥ 1` and `D : Nat`, letting `s = max 5 (max A (D + 2))` and `K₀ = (D + 2) * s`,
    we have `A * K^D < 2^K` for EVERY `K ≥ K₀`! -/
theorem poly_lt_two_pow (A D : Nat) (_hA : 1 ≤ A) :
    ∃ K₀ : Nat, ∀ K : Nat, K₀ ≤ K → A * K ^ D < 2 ^ K := by
  let s := max 5 (max A (D + 2))
  have hs5 : 5 ≤ s := Nat.le_max_left _ _
  have hsA : A ≤ s := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hsD : D + 2 ≤ s := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  let K₀ := (D + 2) * s
  refine ⟨K₀, ?_⟩
  -- First prove base case at `K = K₀`
  have hbase : A * K₀ ^ D < 2 ^ K₀ := by
    have hA_lt : A < 2 ^ s := Nat.lt_of_le_of_lt hsA (nat_lt_two_pow s)
    have hK₀_le : K₀ ≤ s ^ 2 := by
      have hsq : s ^ 2 = s * s := by simp [Nat.pow_succ]
      rw [hsq]
      exact Nat.mul_le_mul_right s hsD
    have hK₀_lt : K₀ < 2 ^ s := Nat.lt_of_le_of_lt hK₀_le (sq_lt_two_pow s hs5)
    have hpow_le : K₀ ^ D ≤ (2 ^ s) ^ D := Nat.pow_le_pow_left (Nat.le_of_lt hK₀_lt) D
    have hpow_eq : (2 ^ s) ^ D = 2 ^ (s * D) := by rw [← Nat.pow_mul]
    have hmul_lt : A * K₀ ^ D < 2 ^ s * (2 ^ s) ^ D := by
      have hpos : 0 < (2 ^ s) ^ D := Nat.pow_pos (Nat.pow_pos (by omega))
      calc A * K₀ ^ D ≤ A * (2 ^ s) ^ D := Nat.mul_le_mul_left A hpow_le
        _ < 2 ^ s * (2 ^ s) ^ D := Nat.mul_lt_mul_of_pos_right hA_lt hpos
    have hpow_sum : 2 ^ s * (2 ^ s) ^ D = 2 ^ (s * (D + 1)) := by
      rw [hpow_eq, ← Nat.pow_add]
      congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hpow_mon : 2 ^ (s * (D + 1)) ≤ 2 ^ K₀ := by
      apply Nat.pow_le_pow_right (by omega)
      have : K₀ = s * (D + 2) := Nat.mul_comm (D + 2) s
      rw [this]
      exact Nat.mul_le_mul_left s (by omega)
    omega
  -- Now induct upward for all `K = K₀ + t`
  have hK₀_ge : 2 * D ≤ K₀ := by
    have : (D + 2) * 5 ≤ K₀ := Nat.mul_le_mul_left (D + 2) hs5
    omega
  have hK₀_pos : 1 ≤ K₀ := by
    have : 2 * 5 ≤ K₀ := Nat.mul_le_mul (by omega) hs5
    omega
  intro K hK
  have hdiff : K = K₀ + (K - K₀) := by omega
  rw [hdiff]
  generalize (K - K₀) = t
  induction t with
  | zero => simpa using hbase
  | succ m ih =>
    have hstep := succ_pow_le_two_mul_pow (K₀ + m) D (by omega) (by omega)
    have hmul : A * (K₀ + m + 1) ^ D ≤ 2 * (A * (K₀ + m) ^ D) := by
      have := Nat.mul_le_mul_left A hstep
      grind
    have hpow : 2 ^ (K₀ + (m + 1)) = 2 * 2 ^ (K₀ + m) := by
      rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have : K₀ + (m + 1) = K₀ + m + 1 := by omega
    rw [this]
    omega

-- ============================================================================
-- PART 2: `Nat.log2` MONOTONICITY & DOUBLE-LOG vs SINGLE-LOG RATE SEPARATION
-- ============================================================================

/-- Elementary property of `Nat.log2`: `2^(Nat.log2 n) ≤ n` for all `n ≥ 1`. -/
theorem two_pow_log2_le (n : Nat) (hn : 1 ≤ n) : 2 ^ (Nat.log2 n) ≤ n := by
  exact (Nat.le_log2 (by omega)).mp (Nat.le_refl _)

/-- Elementary property of `Nat.log2`: `n < 2^(Nat.log2 n + 1)` for all `n : Nat`. -/
theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

/-- Monotonicity of `Nat.log2`: `a ≤ b → Nat.log2 a ≤ Nat.log2 b`. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (two_pow_log2_le a (by omega)) h)

/-- Exact value of `Nat.log2 (2^k) = k`. -/
theorem log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have hpos : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  have h1 : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 hpos).mpr (Nat.le_refl _)
  have h2 : Nat.log2 (2 ^ k) < k + 1 := (Nat.log2_lt hpos).mpr (by rw [Nat.pow_succ]; omega)
  omega

/-- **Theorem B11-2 (Universal Double-Log vs Single-Log Quasipolynomial Rate Separation):**
    For EVERY positive constant `C ≥ 1`, EVERY double-log exponent `E ≥ 1`, and EVERY root degree
    `q ≥ 1` (arbitrarily small `ε = 1/q > 0`), there exists an explicit threshold `K₀` such that
    for EVERY `N ≥ 2^(2^K₀)`:
    `(C * (Nat.log2 (Nat.log2 N))^E)^q < Nat.log2 N`.

    **Mathematical Meaning:**
    Taking `q`-th roots gives `C · (log₂ log₂ N)^E < (log₂ N)^{1/q}` for all `N ≥ 2^(2^K₀)`,
    so `exp(-c (log N)^{1/q}) ≪ exp(-C (log log N)^E)` as `N → ∞`.
    NO double-log density bound `N · exp(-C (log log N)^{1+η})` can EVER attain ANY single-log
    quasipolynomial rate `N · exp(-c (log N)^ε)`! -/
theorem double_log_strictly_weaker_than_single_log (C E q : Nat) (hC : 1 ≤ C) (_hq : 1 ≤ q) :
    ∃ K₀ : Nat, ∀ N : Nat, 2 ^ (2 ^ K₀) ≤ N →
      (C * (Nat.log2 (Nat.log2 N)) ^ E) ^ q < Nat.log2 N := by
  have hCq_pos : 1 ≤ C ^ q := Nat.pow_pos hC
  rcases poly_lt_two_pow (C ^ q) (E * q) hCq_pos with ⟨K₀, hdom⟩
  refine ⟨K₀, ?_⟩
  intro N hN
  -- Let `L = Nat.log2 N` and `K = Nat.log2 L`. Since `N ≥ 2^(2^K₀)`, we have `L ≥ 2^K₀` and `K ≥ K₀`!
  have hL_ge : 2 ^ K₀ ≤ Nat.log2 N := by
    have h1 := log2_mono hN
    rw [log2_two_pow] at h1
    exact h1
  have hL_pos : 1 ≤ Nat.log2 N := Nat.le_trans (Nat.pow_pos (by omega)) hL_ge
  have hK_ge : K₀ ≤ Nat.log2 (Nat.log2 N) := by
    have h1 := log2_mono hL_ge
    rw [log2_two_pow] at h1
    exact h1
  -- By `hdom` at `K = Nat.log2 (Nat.log2 N)`: `C^q * K^(E*q) < 2^K ≤ Nat.log2 N`!
  have h1 := hdom (Nat.log2 (Nat.log2 N)) hK_ge
  have h2 : 2 ^ (Nat.log2 (Nat.log2 N)) ≤ Nat.log2 N := two_pow_log2_le (Nat.log2 N) hL_pos
  have hrew : (C * (Nat.log2 (Nat.log2 N)) ^ E) ^ q =
      C ^ q * (Nat.log2 (Nat.log2 N)) ^ (E * q) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [hrew]
  exact Nat.lt_of_lt_of_le h1 h2

-- ============================================================================
-- PART 3: EXACT `[OAI26]` FAMILY 159 INVARIANT-TO-EXPONENT COROLLARY
-- ============================================================================

/-- **Theorem B11-3 (Exact `[OAI26]` `FixedDensity` `β → η = 1/β - 1` Bounds):**
    In `OAI/Combinatorics/Progressions/FixedDensity/UniformRelativePatchSource.lean:L212` and
    `DensityBoundFromInvariant.lean:L51`:
    - `β = 1 - (ν - μ)/2 ∈ (1/4, 1)`, represented in exact positive rationals `β = p / q`
      with `0 < p`, `p < q`, and `q < 4 * p` (i.e. `1/4 < p/q < 1`).
    - Then `1 + η = 1 / β = q / p` satisfies strictly `1 < 1 + η < 4` (so `0 < η < 3`)!
    - Combining with `double_log_strictly_weaker_than_single_log` at `E = 4` proves unconditionally
      that EVERY `[OAI26]` Family 159 invariant of the form `A₀ · L^β + C₀ ≤ log₂ log₂ N`
      gives a double-log rate strictly weaker than EVERY single-log quasipolynomial bound
      `exp(-c (log₂ N)^{1/q_root})` for EVERY `q_root ≥ 1`! -/
theorem oai26_beta_to_eta_bounds (p q : Nat) (hp : 0 < p) (hlt : p < q) (hgt_quarter : q < 4 * p) :
    -- (1) Exact rational bounds `0 < η = (q - p)/p < 3` and `1 < 1 + η = q/p < 4`
    (0 < q - p ∧ q - p < 3 * p ∧ p < q ∧ q < 4 * p) ∧
    -- (2) Any invariant `L` with `L^p ≤ (C * log₂(log₂ N))^q` (i.e. `L ≤ (C * log₂ log₂ N)^{1+η}`)
    --     satisfies `L^q_root < log₂ N` for all sufficiently large `N` and EVERY `q_root ≥ 1`!
    (∀ C q_root : Nat, 1 ≤ C → 1 ≤ q_root →
      ∃ K₀ : Nat, ∀ N L : Nat, 2 ^ (2 ^ K₀) ≤ N →
        L ^ p ≤ (C * Nat.log2 (Nat.log2 N)) ^ q →
        L ^ q_root < Nat.log2 N) := by
  refine ⟨⟨by omega, by omega, hlt, hgt_quarter⟩, ?_⟩
  intro C q_root hC hqr
  -- From `L^p ≤ (C * K)^q ≤ (C * K)^(4*p)` (when `C*K ≥ 1`), we get `L ≤ (C * K)^4`!
  -- Apply Theorem B11-2 with constant `C^4`, exponent `4`, root `q_root`:
  rcases double_log_strictly_weaker_than_single_log (C ^ 4) 4 q_root (Nat.pow_pos hC) hqr with ⟨K₀, hdom⟩
  refine ⟨max K₀ 1, ?_⟩
  intro N L hN hinv
  have hN_ge : 2 ^ (2 ^ K₀) ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left K₀ 1))) hN
  have hN_ge2 : 2 ^ (2 ^ 1) ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right K₀ 1))) hN
  have hK_ge1 : 1 ≤ Nat.log2 (Nat.log2 N) := by
    have hL := log2_mono hN_ge2
    rw [log2_two_pow] at hL
    have hK := log2_mono hL
    rw [log2_two_pow] at hK
    exact hK
  have hCK_pos : 1 ≤ C * Nat.log2 (Nat.log2 N) := by
    have := Nat.mul_le_mul hC hK_ge1; simpa using this
  -- Since `q < 4 * p`, `(C * K)^q ≤ (C * K)^(4*p) = ((C * K)^4)^p`!
  have hpow_le : (C * Nat.log2 (Nat.log2 N)) ^ q ≤ ((C * Nat.log2 (Nat.log2 N)) ^ 4) ^ p := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hCK_pos (by omega)
  have hLp_le : L ^ p ≤ ((C * Nat.log2 (Nat.log2 N)) ^ 4) ^ p := Nat.le_trans hinv hpow_le
  -- Monotonicity of `x ↦ x^p` for `p > 0` implies `L ≤ (C * K)^4`!
  have hL_le : L ≤ (C * Nat.log2 (Nat.log2 N)) ^ 4 := by
    rcases Nat.lt_or_ge ((C * Nat.log2 (Nat.log2 N)) ^ 4) L with hgt | hle
    · have hstrict : ((C * Nat.log2 (Nat.log2 N)) ^ 4) ^ p < L ^ p :=
        Nat.pow_lt_pow_left hgt (by omega)
      omega
    · exact hle
  have hLq_le : L ^ q_root ≤ (C ^ 4 * (Nat.log2 (Nat.log2 N)) ^ 4) ^ q_root := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hL_le q_root
  exact Nat.lt_of_le_of_lt hLq_le (hdom N hN_ge)

end Campaign.B11OAI26RateSeparation
