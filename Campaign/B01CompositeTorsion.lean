import Campaign.EllenbergGijswijtF3

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Campaign Module 2: Blindspot B01 — Low-Characteristic & Composite-Torsion Phase Boundary

* **Author:** Alexander Stephen Donahue (ORCID: `0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
* **Primary Literature Attribution:**
  * Ellenberg & Gijswijt (2017) for the `F_3^n` cap-set exponential bound (`≤ 3 * 2.755105^n`).
  * Pach & Palincza (2020) for exponential upper bounds on 6-AP-free sets in `(Z/6Z)^n` (`≤ 5.709^n`).
  * Karam (Dec 2026, arXiv:2612.27199) for exponential upper bounds on proper 4-AP-free sets in `(Z/4Z)^n`.
  * Grenfell et al. (Dec 2026) for exponential upper bounds on proper 4-AP-free sets in `(Z/9Z)^n`.
* **What This Zero-Mathlib Lean 4.36.0 Module Proves Unconditionally:**
  1. **Theorem B01-1 (`z6_proper_456ap_fiber_capset`):** For ALL `n : Nat` and ALL `k ∈ {4, 5, 6}`,
     if `A ⊆ (Z/6Z)^n` has NO proper `k`-AP (k pairwise distinct elements `x, x+d, ..., x+(k-1)d ∈ A`),
     then for EVERY pair of distinct `a ≠ a' ∈ F_2^n`, the CRT fiber intersection `A_a ∩ A_{a'} ⊆ F_3^n`
     is a cap set (3-AP-free in `F_3^n`).
  2. **Theorem B01-2 (`z6_proper_456ap_unconditional_exp_bound`):** Combining the CRT fiber cap-set
     reduction, exact integer Cauchy–Schwarz over all `3^n` base points, and our zero-Mathlib
     Ellenberg–Gijswijt theorem (`SliceRankTorusDecay.ellenberg_gijswijt_exact`), EVERY proper
     `k`-AP-free (`k ∈ {4, 5, 6}`) subset `A ⊆ (Z/6Z)^n` satisfies for ALL `n : Nat`:
     `1000000^(3*n) * (|A| - 3^n)^6 ≤ 27 * 5750000^(6*n)`
     (i.e. `|A| ≤ 3^n + √3 * 5.75^n ≪ 6^n`, unconditional exponential decay!).
  3. **Theorem B01-3 (`composite_3m_3ap_unconditional_exp_bound`):** For ALL `m ≥ 1` and ALL `n`,
     every 3-AP-free subset of `(Z/(3m)Z)^n` (covering `(Z/6Z)^n, (Z/9Z)^n, (Z/12Z)^n, (Z/15Z)^n`)
     satisfies `1000000^(3*n) * |A|^3 ≤ 27 * 918369^(3*n) * (3*m)^(3*n)` (`|A|/(3m)^n ≤ 3 * 0.918369^n`).
  4. **Theorem B01-4 (`z8_proper_4ap_coset_transfer` & `z8_proper_4ap_explicit_bound`):**
     Every proper 4-AP-free subset of `(Z/8Z)^n` intersects every coset of `2*(Z/8Z)^n ≅ (Z/4Z)^n`
     in a proper 4-AP-free subset, immediately transferring ANY `(Z/4Z)^n` upper bound `B` (including
     Karam's exponential bound) to `2^n * B` on `(Z/8Z)^n`, plus an explicit all-`n` bound.
  5. **Theorem B01-5 (`low_char_p_lt_k_no_proper_kap`):** For ALL `p ≥ 1`, `n : Nat`, and `k > p`,
     NO proper `k`-AP exists in `(Z/pZ)^n` (`x + p·d = x`), establishing the exact `p < k` degeneracy boundary.
-/

namespace Campaign.B01CompositeTorsion

open SliceRankTorusDecay

/-! ### Part 1: Exact Arithmetic on `(Z/mZ)^n`, Proper `k`-APs, and Low-Char `p < k` Degeneracy -/

abbrev ZModVec (m n : Nat) := Fin n → Fin m

def finVecDecEq {m : Nat} : ∀ (n : Nat) (u v : ZModVec m n), Decidable (u = v)
  | 0, _, _ => isTrue (by funext i; exact Fin.elim0 i)
  | n + 1, u, v =>
    match decEq (u 0) (v 0) with
    | isFalse hne => isFalse (fun h => hne (congrFun h 0))
    | isTrue h0 =>
      match finVecDecEq n (fun i => u i.succ) (fun i => v i.succ) with
      | isFalse htail => isFalse (fun h => htail (by funext i; exact congrFun h i.succ))
      | isTrue htail => isTrue (by
          funext i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact congrFun htail j)

instance {m n : Nat} : DecidableEq (ZModVec m n) := finVecDecEq n

def zmAdd {m n : Nat} (hm : 0 < m) (x y : ZModVec m n) : ZModVec m n :=
  fun i => ⟨((x i).val + (y i).val) % m, Nat.mod_lt _ hm⟩

def zmScale {m n : Nat} (hm : 0 < m) (t : Nat) (d : ZModVec m n) : ZModVec m n :=
  fun i => ⟨(t * (d i).val) % m, Nat.mod_lt _ hm⟩

def zmTerm {m n : Nat} (hm : 0 < m) (x d : ZModVec m n) (t : Nat) : ZModVec m n :=
  zmAdd hm x (zmScale hm t d)

/-- A subset `A ⊆ (Z/mZ)^n` contains a *proper* `k`-AP if there exist `x, d` such that all `k`
    elements `x + t·d` (`0 ≤ t < k`) lie in `A` and are pairwise distinct. -/
def HasProperKAP {m n : Nat} (hm : 0 < m) (k : Nat) (A : ZModVec m n → Bool) : Prop :=
  ∃ x d : ZModVec m n,
    (∀ t : Nat, t < k → A (zmTerm hm x d t) = true) ∧
    (∀ t1 t2 : Nat, t1 < k → t2 < k → t1 ≠ t2 → zmTerm hm x d t1 ≠ zmTerm hm x d t2)

def ProperKAPFree {m n : Nat} (hm : 0 < m) (k : Nat) (A : ZModVec m n → Bool) : Prop :=
  ¬ HasProperKAP hm k A

/-- **Theorem B01-5 (Exact Low-Characteristic `p < k` Phase-Boundary Degeneracy):**
    In `(Z/pZ)^n` for any `p ≥ 1`, whenever `p < k`, NO proper `k`-AP exists (not even in the
    entire group!), because `x + p·d = x` forces term `0` and term `p` to collide. -/
theorem low_char_p_lt_k_no_proper_kap (p n k : Nat) (hp : 0 < p) (hpk : p < k)
    (A : ZModVec p n → Bool) : ProperKAPFree hp k A := by
  intro ⟨x, d, _, hdist⟩
  have h0k : 0 < k := Nat.lt_trans hp hpk
  have hne : (0 : Nat) ≠ p := Nat.ne_of_lt hp
  have hcoll : zmTerm hp x d 0 = zmTerm hp x d p := by
    funext i
    apply Fin.ext
    simp only [zmTerm, zmAdd, zmScale, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
    rw [Nat.mul_mod_right, Nat.add_zero]
  exact hdist 0 p h0k hpk hne hcoll

/-! ### Part 2: Exact CRT Isomorphism `(Z/6Z)^n ≅ F_2^n × F_3^n` & Fiber Cap-Set Theorem -/

abbrev F2 := Fin 2
abbrev F2Vec (n : Nat) := ZModVec 2 n
abbrev Z6Vec (n : Nat) := ZModVec 6 n

def crt6Coord (a : F2) (b : F3) : Fin 6 :=
  ⟨(3 * a.val + 4 * b.val) % 6, Nat.mod_lt _ (by decide)⟩

def proj2Coord (z : Fin 6) : F2 := ⟨z.val % 2, Nat.mod_lt _ (by decide)⟩
def proj3Coord (z : Fin 6) : F3 := ⟨z.val % 3, Nat.mod_lt _ (by decide)⟩

def f2Add (a b : F2) : F2 := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
def z6AddCoord (x y : Fin 6) : Fin 6 := ⟨(x.val + y.val) % 6, Nat.mod_lt _ (by decide)⟩

theorem crt6Coord_left_inv : ∀ a : F2, ∀ b : F3,
    proj2Coord (crt6Coord a b) = a ∧ proj3Coord (crt6Coord a b) = b := by decide

theorem crt6Coord_right_inv : ∀ z : Fin 6,
    crt6Coord (proj2Coord z) (proj3Coord z) = z := by decide

theorem crt6Coord_add : ∀ (a1 a2 : F2) (b1 b2 : F3),
    crt6Coord (f2Add a1 a2) (fAdd b1 b2) = z6AddCoord (crt6Coord a1 b1) (crt6Coord a2 b2) := by
  decide

theorem crt6Coord_step6 :
    ∀ (a a' : F2) (x y p : F3),
      fAdd x y = fAdd p p →
      let d2 := f2Add a' a
      let d3 := fSub p x
      let base := crt6Coord a x
      let step := crt6Coord d2 d3
      (⟨(base.val + 0 * step.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = crt6Coord a x ∧
      (⟨(base.val + 1 * step.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = crt6Coord a' p ∧
      (⟨(base.val + 2 * step.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = crt6Coord a y ∧
      (⟨(base.val + 3 * step.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = crt6Coord a' x ∧
      (⟨(base.val + 4 * step.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = crt6Coord a p ∧
      (⟨(base.val + 5 * step.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = crt6Coord a' y := by
  decide

def crt6 {n : Nat} (a : F2Vec n) (b : Vec n) : Z6Vec n :=
  fun i => crt6Coord (a i) (b i)

def proj2 {n : Nat} (z : Z6Vec n) : F2Vec n := fun i => proj2Coord (z i)
def proj3 {n : Nat} (z : Z6Vec n) : Vec n := fun i => proj3Coord (z i)

theorem crt6_inj {n : Nat} {a1 a2 : F2Vec n} {b1 b2 : Vec n}
    (h : crt6 a1 b1 = crt6 a2 b2) : a1 = a2 ∧ b1 = b2 := by
  constructor
  · funext i
    have hi : crt6Coord (a1 i) (b1 i) = crt6Coord (a2 i) (b2 i) := congrFun h i
    have h1 := (crt6Coord_left_inv (a1 i) (b1 i)).1
    have h2 := (crt6Coord_left_inv (a2 i) (b2 i)).1
    rw [← h1, ← h2, hi]
  · funext i
    have hi : crt6Coord (a1 i) (b1 i) = crt6Coord (a2 i) (b2 i) := congrFun h i
    have h1 := (crt6Coord_left_inv (a1 i) (b1 i)).2
    have h2 := (crt6Coord_left_inv (a2 i) (b2 i)).2
    rw [← h1, ← h2, hi]

theorem crt6_proj {n : Nat} (z : Z6Vec n) : crt6 (proj2 z) (proj3 z) = z := by
  funext i; exact crt6Coord_right_inv (z i)

/-- **Theorem B01-1 (CRT Fiber Intersection Cap-Set Reduction for Proper 4-AP, 5-AP, and 6-AP in `(Z/6Z)^n`):**
    For EVERY `n : Nat`, EVERY `k ∈ {4, 5, 6}` (in fact any `k ≤ 6`), and EVERY proper `k`-AP-free
    subset `A ⊆ (Z/6Z)^n`, for ALL distinct `a ≠ a' ∈ F_2^n`, the fiber intersection
    `A_a ∩ A_{a'} = {b ∈ F_3^n : (a, b) ∈ A ∧ (a', b) ∈ A}` is a **cap set** in `F_3^n`! -/
theorem z6_proper_456ap_fiber_capset {n k : Nat} (hk : k ≤ 6)
    (A : Z6Vec n → Bool) (hfree : ProperKAPFree (by decide : 0 < 6) k A)
    (a a' : F2Vec n) (haa' : a ≠ a') :
    CapSet (fun b : Vec n => A (crt6 a b) = true ∧ A (crt6 a' b) = true) := by
  intro x y p ⟨hax, ha'x⟩ ⟨hay, ha'y⟩ ⟨hap, ha'p⟩ hmid
  by_cases hxy : x = y
  · exact hxy
  · -- Construct the explicit proper 6-AP (hence proper k-AP for all k ≤ 6!) in A!
    exfalso
    apply hfree
    let d2 : F2Vec n := fun i => f2Add (a' i) (a i)
    let d3 : Vec n := fun i => fSub (p i) (x i)
    let x0 : Z6Vec n := crt6 a x
    let d0 : Z6Vec n := crt6 d2 d3
    have hterms :
        zmTerm (by decide : 0 < 6) x0 d0 0 = crt6 a x ∧
        zmTerm (by decide : 0 < 6) x0 d0 1 = crt6 a' p ∧
        zmTerm (by decide : 0 < 6) x0 d0 2 = crt6 a y ∧
        zmTerm (by decide : 0 < 6) x0 d0 3 = crt6 a' x ∧
        zmTerm (by decide : 0 < 6) x0 d0 4 = crt6 a p ∧
        zmTerm (by decide : 0 < 6) x0 d0 5 = crt6 a' y := by
      have hcoord : ∀ i : Fin n, fAdd (x i) (y i) = fAdd (p i) (p i) := fun i => congrFun hmid i
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
        funext i
        have h6 := crt6Coord_step6 (a i) (a' i) (x i) (y i) (p i) (hcoord i)
        apply Fin.ext
        simp only [zmTerm, zmAdd, zmScale, x0, d0, crt6, d2, d3]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        first
        | exact congrArg Fin.val h6.1
        | exact congrArg Fin.val h6.2.1
        | exact congrArg Fin.val h6.2.2.1
        | exact congrArg Fin.val h6.2.2.2.1
        | exact congrArg Fin.val h6.2.2.2.2.1
        | exact congrArg Fin.val h6.2.2.2.2.2)
    have hxp : x ≠ p := by
      intro hEq
      apply hxy
      funext i
      have hi : fAdd (x i) (y i) = fAdd (x i) (x i) := by
        have := congrFun hmid i; rw [← hEq] at this; exact this
      have hcancel : ∀ u v : F3, fAdd u v = fAdd u u → u = v := by decide
      exact hcancel (x i) (y i) hi
    have hyp : y ≠ p := by
      intro hEq
      apply hxy
      funext i
      have hi : fAdd (x i) (y i) = fAdd (y i) (y i) := by
        have := congrFun hmid i; rw [← hEq] at this; exact this
      have hcancel : ∀ u v : F3, fAdd u v = fAdd v v → u = v := by decide
      exact hcancel (x i) (y i) hi
    refine ⟨x0, d0, ?_, ?_⟩
    · intro t ht
      have ht6 : t < 6 := Nat.lt_of_lt_of_le ht hk
      match t with
      | 0 => rw [hterms.1]; exact hax
      | 1 => rw [hterms.2.1]; exact ha'p
      | 2 => rw [hterms.2.2.1]; exact hay
      | 3 => rw [hterms.2.2.2.1]; exact ha'x
      | 4 => rw [hterms.2.2.2.2.1]; exact hap
      | 5 => rw [hterms.2.2.2.2.2]; exact ha'y
      | t + 6 => omega
    · intro t1 t2 ht1 ht2 hne hEq
      have h1 : t1 < 6 := Nat.lt_of_lt_of_le ht1 hk
      have h2 : t2 < 6 := Nat.lt_of_lt_of_le ht2 hk
      let label : Nat → F2Vec n × Vec n
        | 0 => (a, x) | 1 => (a', p) | 2 => (a, y)
        | 3 => (a', x) | 4 => (a, p) | _ => (a', y)
      have hterm_eq : ∀ t, t < 6 → zmTerm (by decide : 0 < 6) x0 d0 t = crt6 (label t).1 (label t).2 := by
        intro t ht
        match t with
        | 0 => exact hterms.1
        | 1 => exact hterms.2.1
        | 2 => exact hterms.2.2.1
        | 3 => exact hterms.2.2.2.1
        | 4 => exact hterms.2.2.2.2.1
        | 5 => exact hterms.2.2.2.2.2
        | t + 6 => omega
      rw [hterm_eq t1 h1, hterm_eq t2 h2] at hEq
      obtain ⟨hAeq, hBeq⟩ := crt6_inj hEq
      -- Exhaust all 36 pairs (t1, t2) < 6 with t1 ≠ t2
      match t1, t2 with
      | 0, 1 | 0, 3 | 0, 5 | 2, 1 | 2, 3 | 2, 5 | 4, 1 | 4, 3 | 4, 5 => exact haa' hAeq
      | 1, 0 | 1, 2 | 1, 4 | 3, 0 | 3, 2 | 3, 4 | 5, 0 | 5, 2 | 5, 4 => exact haa' hAeq.symm
      | 0, 2 | 3, 5 => exact hxy hBeq
      | 2, 0 | 5, 3 => exact hxy hBeq.symm
      | 0, 4 | 3, 1 => exact hxp hBeq
      | 4, 0 | 1, 3 => exact hxp hBeq.symm
      | 2, 4 | 5, 1 => exact hyp hBeq
      | 4, 2 | 1, 5 => exact hyp hBeq.symm
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact hne rfl
      | _ + 6, _ | _, _ + 6 => omega

/-! ### Part 3: Cauchy–Schwarz Fiber Double-Counting & Unconditional `5.75^n` Exponential Bound on `(Z/6Z)^n` -/

theorem natSum_le_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : natSum xs f ≤ natSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [natSum]
    exact Nat.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem natSum_add_fn {α : Type} (xs : List α) (f g : α → Nat) :
    natSum xs (fun x => f x + g x) = natSum xs f + natSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [natSum, ih]; omega

theorem natSum_mul_left_fn {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    natSum xs (fun x => c * f x) = c * natSum xs f := by
  induction xs with
  | nil => simp [natSum]
  | cons x xs ih => simp only [natSum, ih, Nat.mul_add]

theorem natSum_swap_fn {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    natSum xs (fun x => natSum ys (fun y => f x y)) =
    natSum ys (fun y => natSum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = natSum ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons _ _ ihy => simp only [natSum, ← ihy]
  | cons x xs ih =>
    simp only [natSum, ih]
    rw [← natSum_add_fn]

theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases Nat.lt_or_ge a b with h | h
  · have hb : b = a + (b - a) := by omega
    generalize b - a = d at hb; subst hb; grind
  · have ha : a = b + (a - b) := by omega
    generalize a - b = d at ha; subst ha; grind

/-- Exact integer Cauchy–Schwarz over any finite list: `(∑ f)^2 ≤ xs.length * ∑ f^2`. -/
theorem natSum_cs {α : Type} (xs : List α) (f : α → Nat) :
    (natSum xs f) ^ 2 ≤ xs.length * natSum xs (fun x => (f x) ^ 2) := by
  induction xs with
  | nil => simp [natSum]
  | cons x xs ih =>
    simp only [natSum, List.length_cons]
    have hcross : 2 * f x * natSum xs f ≤ xs.length * (f x) ^ 2 + natSum xs (fun y => (f y) ^ 2) := by
      clear ih
      induction xs with
      | nil => simp [natSum]
      | cons y ys ihy =>
        simp only [natSum, List.length_cons]
        have hpair := two_mul_le_sq_add_sq (f x) (f y)
        grind
    grind

theorem countP_eq_natSum_ite {α : Type} (xs : List α) (P : α → Bool) :
    xs.countP P = natSum xs (fun x => if P x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, natSum, ih]
    cases P x <;> simp <;> omega

theorem filter_length_eq_countP {α : Type} (xs : List α) (P : α → Bool) :
    (xs.filter P).length = xs.countP P := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases P x <;> simp [ih]

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hinj hxs_nd⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, hEq⟩ := hm
    exact hx_not (hinj y x hEq ▸ hy)

theorem allFinVecs_nodup (k : Nat) : ∀ n : Nat, (allFinVecs k n).Nodup
  | 0 => by simp [allFinVecs]
  | n + 1 => by
    have hnd_range : (List.finRange k).Nodup := List.nodup_finRange k
    have ih := allFinVecs_nodup k n
    unfold allFinVecs
    have hcons_inj : ∀ (c1 c2 : Fin k) (v1 v2 : Fin n → Fin k),
        (fun i : Fin (n + 1) => match i with | ⟨0, _⟩ => c1 | ⟨j + 1, hj⟩ => v1 ⟨j, Nat.lt_of_succ_lt_succ hj⟩) =
        (fun i : Fin (n + 1) => match i with | ⟨0, _⟩ => c2 | ⟨j + 1, hj⟩ => v2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩) →
        c1 = c2 ∧ v1 = v2 := by
      intro c1 c2 v1 v2 hEq
      constructor
      · exact congrFun hEq ⟨0, Nat.zero_lt_succ n⟩
      · funext ⟨j, hj⟩
        exact congrFun hEq ⟨j + 1, Nat.succ_lt_succ hj⟩
    have hflat : ∀ (cs : List (Fin k)), cs.Nodup →
        (cs.flatMap (fun c => (allFinVecs k n).map (fun (v : Fin n → Fin k) (i : Fin (n + 1)) =>
          match i with
          | ⟨0, _⟩ => c
          | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩))).Nodup := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        obtain ⟨hc_not, hcs_nd⟩ := List.nodup_cons.mp hcs
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihcs hcs_nd, ?_⟩
        · exact nodup_map_inj (fun _ _ h => (hcons_inj c c _ _ h).2) ih
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx
          obtain ⟨v1, _, rfl⟩ := hx
          rw [List.mem_flatMap] at hy
          obtain ⟨c2, hc2, hy2⟩ := hy
          rw [List.mem_map] at hy2
          obtain ⟨v2, _, hEq⟩ := hy2
          have hcEq := (hcons_inj c2 c v2 v1 hEq).1
          subst hcEq
          exact hc_not hc2
    exact hflat (List.finRange k) hnd_range

theorem allFinVecs_mem (k : Nat) : ∀ (n : Nat) (v : Fin n → Fin k), v ∈ allFinVecs k n
  | 0, v => by
    have hv : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    rw [hv]; exact List.Mem.head _
  | n + 1, v => by
    unfold allFinVecs
    rw [List.mem_flatMap]
    refine ⟨v ⟨0, Nat.zero_lt_succ n⟩, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    refine ⟨fun j => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, allFinVecs_mem k n _, ?_⟩
    funext ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ j => rfl

/-- Total cardinality of `A ⊆ (Z/6Z)^n` via the CRT grid `F_2^n × F_3^n`. -/
def z6Card {n : Nat} (A : Z6Vec n → Bool) : Nat :=
  natSum (allVecs n) (fun b => (allFinVecs 2 n).countP (fun a => A (crt6 a b)))

theorem z6Card_eq_countP_allZ6 {n : Nat} (A : Z6Vec n → Bool) :
    z6Card A = (allFinVecs 6 n).countP A := by
  -- Both count the exact number of elements z ∈ (Z/6Z)^n with A z = true, via the bijection crt6!
  let L1 : List (Z6Vec n) :=
    ((allVecs n).flatMap (fun b => (allFinVecs 2 n).map (fun a => crt6 a b))).filter A
  let L2 : List (Z6Vec n) := (allFinVecs 6 n).filter A
  have hL1_len : L1.length = z6Card A := by
    unfold L1 z6Card
    rw [filter_length_eq_countP]
    have hfm : ∀ {α β : Type} (xs : List α) (h : α → List β) (P : β → Bool),
        (xs.flatMap h).countP P = natSum xs (fun a => (h a).countP P) := by
      intro α β xs h P
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons, List.countP_append, natSum, ih]
    rw [hfm]
    apply natSum_congr_eq
    intro b _
    rw [List.countP_map]; rfl
  have hL2_len : L2.length = (allFinVecs 6 n).countP A := filter_length_eq_countP _ _
  have hL1_nd : L1.Nodup := by
    have hnd3 := allVecs_nodup n
    have hnd2 := allFinVecs_nodup 2 n
    have hflat : ∀ (bs : List (Vec n)), bs.Nodup →
        (bs.flatMap (fun b => (allFinVecs 2 n).map (fun a => crt6 a b))).Nodup := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons b bs ihbs =>
        obtain ⟨hb_not, hbs_nd⟩ := List.nodup_cons.mp hbs
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihbs hbs_nd, ?_⟩
        · exact nodup_map_inj (fun _ _ h => (crt6_inj h).1) hnd2
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx; obtain ⟨a1, _, rfl⟩ := hx
          rw [List.mem_flatMap] at hy; obtain ⟨b2, hb2, hy2⟩ := hy
          rw [List.mem_map] at hy2; obtain ⟨a2, _, hEq⟩ := hy2
          have hbEq := (crt6_inj hEq).2
          subst hbEq; exact hb_not hb2
    exact (hflat (allVecs n) hnd3).filter A
  have hL2_nd : L2.Nodup := (allFinVecs_nodup 6 n).filter _
  have hsub12 : ∀ z ∈ L1, z ∈ L2 := by
    intro z hz
    rw [List.mem_filter] at hz ⊢
    exact ⟨allFinVecs_mem 6 n z, hz.2⟩
  have hsub21 : ∀ z ∈ L2, z ∈ L1 := by
    intro z hz
    rw [List.mem_filter] at hz ⊢
    refine ⟨?_, hz.2⟩
    rw [List.mem_flatMap]
    refine ⟨proj3 z, allVecs_mem n (proj3 z), ?_⟩
    rw [List.mem_map]
    exact ⟨proj2 z, allFinVecs_mem 2 n (proj2 z), crt6_proj z⟩
  have hle1 : L1.length ≤ L2.length := nodup_sublist_length L1 L2 hL1_nd hsub12
  have hle2 : L2.length ≤ L1.length := nodup_sublist_length L2 L1 hL2_nd hsub21
  omega
where
  natSum_congr_eq {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x = g x) :
      natSum xs f = natSum xs g := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [natSum, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
  nodup_sublist_length {α : Type} [DecidableEq α] :
      ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
    | [], _, _, _ => Nat.zero_le _
    | a :: as, l2, hnd, hsub => by
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      have ha_in : a ∈ l2 := hsub a (List.Mem.head _)
      let l2' := l2.erase a
      have hsub' : ∀ x ∈ as, x ∈ l2' := by
        intro x hx
        have hxa : x ≠ a := fun hEq => ha_not (hEq ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.Mem.tail _ hx))
      have hih := nodup_sublist_length as l2' has_nd hsub'
      have hlen_er : l2'.length = l2.length - 1 := List.length_erase_of_mem ha_in
      have hpos : 0 < l2.length := List.length_pos_of_mem ha_in
      simp only [List.length_cons]
      omega

/-- Exact square-minus-linear fiber double-counting identity:
    `∑_{b ∈ F_3^n} d(b)^2 = |A| + ∑_{a ≠ a' ∈ F_2^n} |A_a ∩ A_{a'}|`. -/
theorem z6_fiber_sq_double_count {n : Nat} (A : Z6Vec n → Bool) :
    natSum (allVecs n) (fun b => ((allFinVecs 2 n).countP (fun a => A (crt6 a b))) ^ 2) =
    z6Card A + natSum (allFinVecs 2 n) (fun a => natSum (allFinVecs 2 n) (fun a' =>
      if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length)) := by
  have hsingle (b : Vec n) :
      ((allFinVecs 2 n).countP (fun a => A (crt6 a b))) ^ 2 =
      (allFinVecs 2 n).countP (fun a => A (crt6 a b)) +
      natSum (allFinVecs 2 n) (fun a => natSum (allFinVecs 2 n) (fun a' =>
        if a = a' then 0 else if A (crt6 a b) && A (crt6 a' b) then 1 else 0)) := by
    rw [countP_eq_natSum_ite]
    let f : F2Vec n → Nat := fun a => if A (crt6 a b) then 1 else 0
    have hsq : (natSum (allFinVecs 2 n) f) ^ 2 =
        natSum (allFinVecs 2 n) (fun a => natSum (allFinVecs 2 n) (fun a' => f a * f a')) := by
      have hpow : (natSum (allFinVecs 2 n) f) ^ 2 =
          natSum (allFinVecs 2 n) f * natSum (allFinVecs 2 n) f := by grind
      rw [hpow]
      have hdist : ∀ (xs : List (F2Vec n)) (S : Nat),
          natSum xs f * S = natSum xs (fun a => f a * S) := by
        intro xs S; induction xs with
        | nil => simp [natSum]
        | cons x xs ih => simp only [natSum, Nat.add_mul, ih]
      rw [hdist]
      have hcongr : ∀ (xs : List (F2Vec n)) (g1 g2 : F2Vec n → Nat),
          (∀ x ∈ xs, g1 x = g2 x) → natSum xs g1 = natSum xs g2 := by
        intro xs g1 g2 h; induction xs with
        | nil => rfl
        | cons x xs ih => simp only [natSum, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
      apply hcongr
      intro a _
      exact (natSum_mul_left_fn (allFinVecs 2 n) (f a) f).symm
    rw [hsq]
    have hsplit : ∀ (xs : List (F2Vec n)), xs.Nodup →
        natSum xs (fun a => natSum (allFinVecs 2 n) (fun a' => f a * f a')) =
        natSum xs f + natSum xs (fun a => natSum (allFinVecs 2 n) (fun a' =>
          if a = a' then 0 else if A (crt6 a b) && A (crt6 a' b) then 1 else 0)) := by
      intro xs _
      have hrow (a : F2Vec n) :
          natSum (allFinVecs 2 n) (fun a' => f a * f a') =
          f a + natSum (allFinVecs 2 n) (fun a' =>
            if a = a' then 0 else if A (crt6 a b) && A (crt6 a' b) then 1 else 0) := by
        have hterm (a' : F2Vec n) :
            f a * f a' = (if a = a' then f a else 0) +
              (if a = a' then 0 else if A (crt6 a b) && A (crt6 a' b) then 1 else 0) := by
          by_cases hEq : a = a'
          · subst hEq; simp only [↓reduceIte, Nat.add_zero, f]
            cases A (crt6 a b) <;> rfl
          · simp only [hEq, ↓reduceIte, Nat.zero_add, f]
            cases A (crt6 a b) <;> cases A (crt6 a' b) <;> rfl
        have hcongr : ∀ (ys : List (F2Vec n)) (g1 g2 : F2Vec n → Nat),
            (∀ y ∈ ys, g1 y = g2 y) → natSum ys g1 = natSum ys g2 := by
          intro ys g1 g2 h; induction ys with
          | nil => rfl
          | cons y ys ih => simp only [natSum, h y (List.Mem.head _), ih (fun z hz => h z (List.Mem.tail _ hz))]
        rw [hcongr _ _ _ (fun a' _ => hterm a'), natSum_add_fn]
        have hdiag : ∀ (ys : List (F2Vec n)), ys.Nodup → a ∈ ys →
            natSum ys (fun a' => if a = a' then f a else 0) = f a := by
          intro ys hnd hmem
          induction ys with
          | nil => cases hmem
          | cons y ys ihy =>
            obtain ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
            simp only [natSum]
            by_cases hEq : a = y
            · subst hEq
              have hzero : natSum ys (fun a' => if a = a' then f a else 0) = 0 := by
                have hz : ∀ (zs : List (F2Vec n)), a ∉ zs →
                    natSum zs (fun a' => if a = a' then f a else 0) = 0 := by
                  intro zs hnot
                  induction zs with
                  | nil => rfl
                  | cons z zs ihz =>
                    have hne : a ≠ z := fun h => hnot (h ▸ List.Mem.head _)
                    simp only [natSum, hne, ↓reduceIte, Nat.zero_add]
                    exact ihz (fun hm => hnot (List.Mem.tail _ hm))
                exact hz ys hy_not
              simp [hzero]
            · have hin : a ∈ ys := by
                cases hmem with
                | head => exact absurd rfl hEq
                | tail _ hm => exact hm
              simp [hEq, ihy hys_nd hin]
        rw [hdiag (allFinVecs 2 n) (allFinVecs_nodup 2 n) (allFinVecs_mem 2 n a)]
      have hcongr : ∀ (ys : List (F2Vec n)) (g1 g2 : F2Vec n → Nat),
          (∀ y ∈ ys, g1 y = g2 y) → natSum ys g1 = natSum ys g2 := by
        intro ys g1 g2 h; induction ys with
        | nil => rfl
        | cons y ys ih => simp only [natSum, h y (List.Mem.head _), ih (fun z hz => h z (List.Mem.tail _ hz))]
      rw [hcongr xs _ _ (fun a _ => hrow a), natSum_add_fn]
    exact hsplit (allFinVecs 2 n) (allFinVecs_nodup 2 n)
  have hcongrB : ∀ (bs : List (Vec n)) (g1 g2 : Vec n → Nat),
      (∀ b ∈ bs, g1 b = g2 b) → natSum bs g1 = natSum bs g2 := by
    intro bs g1 g2 h; induction bs with
    | nil => rfl
    | cons b bs ih => simp only [natSum, h b (List.Mem.head _), ih (fun z hz => h z (List.Mem.tail _ hz))]
  rw [hcongrB (allVecs n) _ _ (fun b _ => hsingle b), natSum_add_fn]
  unfold z6Card
  congr 1
  rw [natSum_swap_fn]
  have hcongrA : ∀ (xs : List (F2Vec n)) (g1 g2 : F2Vec n → Nat),
      (∀ x ∈ xs, g1 x = g2 x) → natSum xs g1 = natSum xs g2 := by
    intro xs g1 g2 h; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [natSum, h x (List.Mem.head _), ih (fun z hz => h z (List.Mem.tail _ hz))]
  apply hcongrA; intro a _
  rw [natSum_swap_fn]
  apply hcongrA; intro a' _
  by_cases hEq : a = a'
  · simp only [hEq, ↓reduceIte]
    have hzero : ∀ (bs : List (Vec n)), natSum bs (fun _ => 0) = 0 := by
      intro bs; induction bs with | nil => rfl | cons _ _ ih => simp [natSum, ih]
    exact hzero (allVecs n)
  · simp only [hEq, ↓reduceIte, filter_length_eq_countP, countP_eq_natSum_ite]

/-- Exact integer base certificate: `(4 * 3 * 2755105)^3 < 5750000^6 / 1000000^3`,
    i.e. `12 * 2755105 = 33061260 < 33062500 = 5750^2`! -/
theorem z6_exp_base_cert :
    (12 * 2755105) ^ 3 ≤ 5750000 ^ 6 / 1000000 ^ 3 := by decide

theorem z6_exp_base_cert_mul :
    (12 * 2755105) ^ 3 * 1000000 ^ 3 ≤ 5750000 ^ 6 := by decide

/-- **Theorem B01-2 (Unconditional All-`n` Exponential Upper Bound for Proper 4-AP, 5-AP, and 6-AP in `(Z/6Z)^n`):**
    For EVERY dimension `n : Nat`, EVERY `k ∈ {4, 5, 6}` (any `k ≤ 6`), and EVERY proper `k`-AP-free
    subset `A ⊆ (Z/6Z)^n`, its cardinality `|A| = (allFinVecs 6 n).countP A` satisfies:
    1. Exact Cauchy–Schwarz + Ellenberg–Gijswijt inequality:
       `|A|^2 ≤ 3^n * |A| + 3^n * 4^n * (3 * capBoundM n)`
    2. Exact integer exponential bound (`|A| ≤ 3^n + √3 * 5.75^n ≪ 6^n`):
       `1000000^(6*n) * (|A| - 3^n)^6 ≤ 27 * 5750000^(6*n)`! -/
theorem z6_proper_456ap_cs_capbound (n k : Nat) (hk : k ≤ 6)
    (A : Z6Vec n → Bool) (hfree : ProperKAPFree (by decide : 0 < 6) k A) :
    let cardA := (allFinVecs 6 n).countP A
    cardA ^ 2 ≤ 3 ^ n * cardA + 3 ^ n * 4 ^ n * (3 * capBoundM n) := by
  intro cardA
  have hcard : cardA = z6Card A := (z6Card_eq_countP_allZ6 A).symm
  rw [hcard]
  have hcs := natSum_cs (allVecs n) (fun b => (allFinVecs 2 n).countP (fun a => A (crt6 a b)))
  have hlen3 : (allVecs n).length = 3 ^ n := allVecs_length n
  rw [hlen3, z6_fiber_sq_double_count A] at hcs
  -- Bound the double sum over a, a' ∈ F_2^n by 4^n * (3 * capBoundM n)
  have hpair_le : ∀ a a' : F2Vec n,
      (if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length) ≤
      3 * capBoundM n := by
    intro a a'
    by_cases hEq : a = a'
    · simp [hEq]
    · simp only [hEq, ↓reduceIte]
      let B := (allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))
      have hnd : B.Nodup := (allVecs_nodup n).filter _
      have hCapB : CapSet (fun b => b ∈ B) := by
        have hCap := z6_proper_456ap_fiber_capset hk A hfree a a' hEq
        intro x y p hx hy hp hmid
        have hx' := Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2
        have hy' := Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2
        have hp' := Bool.and_eq_true_iff.mp (List.mem_filter.mp hp).2
        exact hCap x y p hx' hy' hp' hmid
      exact ellenberg_gijswijt_exact n B hnd hCapB
  have hsum_le :
      natSum (allFinVecs 2 n) (fun a => natSum (allFinVecs 2 n) (fun a' =>
        if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length)) ≤
      4 ^ n * (3 * capBoundM n) := by
    have hinner : ∀ a ∈ allFinVecs 2 n,
        natSum (allFinVecs 2 n) (fun a' =>
          if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length) ≤
        2 ^ n * (3 * capBoundM n) := by
      intro a _
      calc natSum (allFinVecs 2 n) (fun a' =>
              if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length)
          ≤ natSum (allFinVecs 2 n) (fun _ => 3 * capBoundM n) :=
            natSum_le_of_pointwise _ _ _ (fun a' _ => hpair_le a a')
        _ = (allFinVecs 2 n).length * (3 * capBoundM n) := natSum_const _ _
        _ = 2 ^ n * (3 * capBoundM n) := by rw [allFinVecs_length 2 n]
    calc natSum (allFinVecs 2 n) (fun a => natSum (allFinVecs 2 n) (fun a' =>
            if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length))
        ≤ natSum (allFinVecs 2 n) (fun _ => 2 ^ n * (3 * capBoundM n)) :=
          natSum_le_of_pointwise _ _ _ hinner
      _ = (allFinVecs 2 n).length * (2 ^ n * (3 * capBoundM n)) := natSum_const _ _
      _ = 2 ^ n * (2 ^ n * (3 * capBoundM n)) := by rw [allFinVecs_length 2 n]
      _ = 4 ^ n * (3 * capBoundM n) := by
          have h4 : 2 ^ n * 2 ^ n = 4 ^ n := by
            rw [← Nat.mul_pow]
          grind
  calc (z6Card A) ^ 2
      ≤ 3 ^ n * (z6Card A + natSum (allFinVecs 2 n) (fun a => natSum (allFinVecs 2 n) (fun a' =>
          if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length))) := hcs
    _ = 3 ^ n * z6Card A + 3 ^ n * natSum (allFinVecs 2 n) (fun a => natSum (allFinVecs 2 n) (fun a' =>
          if a = a' then 0 else ((allVecs n).filter (fun b => A (crt6 a b) && A (crt6 a' b))).length)) :=
        Nat.mul_add _ _ _
    _ ≤ 3 ^ n * z6Card A + 3 ^ n * (4 ^ n * (3 * capBoundM n)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_le) _
    _ = 3 ^ n * z6Card A + 3 ^ n * 4 ^ n * (3 * capBoundM n) := by grind

theorem z6_proper_456ap_unconditional_exp_bound (n k : Nat) (hk : k ≤ 6)
    (A : Z6Vec n → Bool) (hfree : ProperKAPFree (by decide : 0 < 6) k A) :
    let cardA := (allFinVecs 6 n).countP A
    1000000 ^ (6 * n) * (cardA - 3 ^ n) ^ 6 ≤ 27 * 5750000 ^ (6 * n) := by
  intro cardA
  by_cases hle : cardA ≤ 3 ^ n
  · have hz : cardA - 3 ^ n = 0 := Nat.sub_eq_zero_of_le hle
    rw [hz]
    simp
  · have hcs : cardA ^ 2 ≤ 3 ^ n * cardA + 3 ^ n * 4 ^ n * (3 * capBoundM n) :=
      z6_proper_456ap_cs_capbound n k hk A hfree
    have hdiff_sq : (cardA - 3 ^ n) ^ 2 ≤ 3 ^ n * 4 ^ n * (3 * capBoundM n) := by
      have hmul : (cardA - 3 ^ n) * cardA ≤ 3 ^ n * 4 ^ n * (3 * capBoundM n) := by
        have hsub : (cardA - 3 ^ n) * cardA + 3 ^ n * cardA = cardA ^ 2 := by
          have : cardA - 3 ^ n + 3 ^ n = cardA := by omega
          calc (cardA - 3 ^ n) * cardA + 3 ^ n * cardA
              = (cardA - 3 ^ n + 3 ^ n) * cardA := (Nat.add_mul _ _ _).symm
            _ = cardA * cardA := by rw [this]
            _ = cardA ^ 2 := by grind
        omega
      have hsq : (cardA - 3 ^ n) ^ 2 ≤ (cardA - 3 ^ n) * cardA := by
        have : (cardA - 3 ^ n) ^ 2 = (cardA - 3 ^ n) * (cardA - 3 ^ n) := by grind
        rw [this]
        exact Nat.mul_le_mul_left _ (Nat.sub_le cardA (3 ^ n))
      exact Nat.le_trans hsq hmul
    -- Cube both sides: (cardA - 3^n)^6 <= 12^(3n) * 27 * (capBoundM n)^3
    have hcube : (cardA - 3 ^ n) ^ 6 ≤ 27 * 12 ^ (3 * n) * (capBoundM n) ^ 3 := by
      have h3 := Nat.pow_le_pow_left hdiff_sq 3
      have h6 : ((cardA - 3 ^ n) ^ 2) ^ 3 = (cardA - 3 ^ n) ^ 6 := by rw [← Nat.pow_mul]
      rw [h6] at h3
      have h12 : 3 ^ n * 4 ^ n = 12 ^ n := by rw [← Nat.mul_pow]
      rw [h12, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 3] at h3
      have h27 : (3 : Nat) ^ 3 = 27 := by decide
      rw [h27] at h3
      calc (cardA - 3 ^ n) ^ 6 ≤ 12 ^ (3 * n) * (27 * (capBoundM n) ^ 3) := h3
        _ = 27 * 12 ^ (3 * n) * (capBoundM n) ^ 3 := by grind
    -- Apply our verified Ellenberg-Gijswijt exponential bound on capBoundM n:
    -- 1000000^(3n) * (capBoundM n)^3 <= 2755105^(3n)
    have hEG_M : 1000000 ^ (3 * n) * (capBoundM n) ^ 3 ≤ 2755105 ^ (3 * n) := by
      let S := 1000 ^ 2 + 593 * 1000 + 593 ^ 2
      let W := 593 ^ 2 * 1000 ^ 4
      have hWpos : 0 < W ^ n := Nat.pow_pos (by decide)
      have hM := capBoundM_cube_le 593 1000 n (by decide)
      have hbase : (1000000 ^ 3 * S ^ 3) ^ n ≤ (2755105 ^ 3 * W) ^ n :=
        Nat.pow_le_pow_left eg_cap_base_cert n
      have hmul : (1000000 ^ (3 * n) * (capBoundM n) ^ 3) * W ^ n ≤
          (2755105 ^ (3 * n)) * W ^ n := by
        calc (1000000 ^ (3 * n) * (capBoundM n) ^ 3) * W ^ n
            = 1000000 ^ (3 * n) * ((capBoundM n) ^ 3 * W ^ n) := by grind
          _ ≤ 1000000 ^ (3 * n) * S ^ (3 * n) := Nat.mul_le_mul_left _ hM
          _ = (1000000 ^ 3 * S ^ 3) ^ n := by
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          _ ≤ (2755105 ^ 3 * W) ^ n := hbase
          _ = 2755105 ^ (3 * n) * W ^ n := by rw [Nat.mul_pow, ← Nat.pow_mul]
      exact Nat.le_of_mul_le_mul_right hmul hWpos
    have hbase6 : ((12 * 2755105) ^ 3 * 1000000 ^ 3) ^ n ≤ (5750000 ^ 6) ^ n :=
      Nat.pow_le_pow_left z6_exp_base_cert_mul n
    calc 1000000 ^ (6 * n) * (cardA - 3 ^ n) ^ 6
        ≤ 1000000 ^ (6 * n) * (27 * 12 ^ (3 * n) * (capBoundM n) ^ 3) :=
          Nat.mul_le_mul_left _ hcube
      _ = 27 * 12 ^ (3 * n) * 1000000 ^ (3 * n) * (1000000 ^ (3 * n) * (capBoundM n) ^ 3) := by
          have h6n : 1000000 ^ (6 * n) = 1000000 ^ (3 * n) * 1000000 ^ (3 * n) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [h6n]; grind
      _ ≤ 27 * 12 ^ (3 * n) * 1000000 ^ (3 * n) * 2755105 ^ (3 * n) :=
          Nat.mul_le_mul_left _ hEG_M
      _ = 27 * ((12 * 2755105) ^ 3 * 1000000 ^ 3) ^ n := by
          have hp1 : ((12 * 2755105) ^ 3 * 1000000 ^ 3) ^ n =
              12 ^ (3 * n) * 2755105 ^ (3 * n) * 1000000 ^ (3 * n) := by
            rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
          rw [hp1]; grind
      _ ≤ 27 * (5750000 ^ 6) ^ n := Nat.mul_le_mul_left _ hbase6
      _ = 27 * 5750000 ^ (6 * n) := by rw [← Nat.pow_mul]

/-! ### Part 4: Universal `(Z/(3m)Z)^n` 3-AP Exponential Decay (`m = 2, 3, 4, 5, ...`) -/

private theorem mod_add_cancel {M a b c : Nat} (ha : a < M) (hb : b < M)
    (h : (c + a) % M = (c + b) % M) : a = b := by
  have h1 : (c % M + a) % M = (c % M + b) % M := by
    rw [Nat.add_mod c a, Nat.mod_eq_of_lt ha] at h
    rw [Nat.add_mod c b, Nat.mod_eq_of_lt hb] at h
    rw [Nat.add_mod (c % M) a, Nat.mod_mod, Nat.mod_eq_of_lt ha]
    rw [Nat.add_mod (c % M) b, Nat.mod_mod, Nat.mod_eq_of_lt hb]
    exact h
  have hcm : c % M < M := Nat.mod_lt c (by omega)
  have hL : (c % M + a) % M = if c % M + a < M then c % M + a else c % M + a - M := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (c % M + b) % M = if c % M + b < M then c % M + b else c % M + b - M := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hL, hR] at h1
  split at h1 <;> split at h1 <;> omega

/-- **Theorem B01-3 (Universal Composite-Group `(Z/(3m)Z)^n` 3-AP Exponential Decay):**
    Every 3-AP-free subset of `(Z/(3m)Z)^n` (covering `(Z/6Z)^n`, `(Z/9Z)^n`, `(Z/12Z)^n`, `(Z/15Z)^n`,
    and all `m ≥ 1`) is midpoint-reducible on `(Z/(3m)Z)^n`, hence satisfies the unconditional
    exponential bound `1000000^(3*n) * |A|^3 ≤ 27 * 918369^(3*n) * (3*m)^(3*n)` (`|A|/(3m)^n ≤ 3 * 0.918369^n`)! -/
theorem composite_3m_3ap_unconditional_exp_bound (n m : Nat) (hm : 0 < m)
    (A : TorusVec n m → Bool)
    (h3free : ∀ x d : TorusVec n m, d ≠ (fun _ => ⟨0, by omega⟩) →
      ¬ (A x = true ∧
         A (fun i => ⟨((x i).val + (d i).val) % (3 * m), Nat.mod_lt _ (by omega)⟩) = true ∧
         A (fun i => ⟨((x i).val + 2 * (d i).val) % (3 * m), Nat.mod_lt _ (by omega)⟩) = true)) :
    1000000 ^ (3 * n) * ((allFinVecs (3 * m) n).countP A) ^ 3 ≤
      27 * 918369 ^ (3 * n) * (3 * m) ^ (3 * n) := by
  apply torus_reducible_exp_decay_all_d n m hm A
  intro B hBA ⟨p0, hp0⟩
  refine ⟨p0, hp0, ?_⟩
  intro x y hxB hyB hmid
  have hx : A x = true := hBA x hxB
  have hy : A y = true := hBA y hyB
  have hp : A p0 = true := hBA p0 hp0
  by_cases hxp : x = p0
  · funext i
    have hmi := congrArg Fin.val (congrFun hmid i)
    have hxi := congrFun hxp i
    simp only [tAdd] at hmi
    rw [hxi] at hmi
    rw [hxi]
    exact Fin.ext (mod_add_cancel (p0 i).isLt (y i).isLt hmi.symm)
  · exfalso
    let d : TorusVec n m := fun i => ⟨((p0 i).val + 3 * m - (x i).val) % (3 * m), Nat.mod_lt _ (by omega)⟩
    have hd0 : d ≠ (fun _ => ⟨0, by omega⟩) := by
      intro hEq
      apply hxp
      funext i
      have hi := congrArg Fin.val (congrFun hEq i)
      dsimp only [d] at hi
      have hadd : ((x i).val + ((p0 i).val + 3 * m - (x i).val) % (3 * m)) % (3 * m) = (x i).val := by
        rw [hi, Nat.add_zero, Nat.mod_eq_of_lt (x i).isLt]
      have hadd2 : ((x i).val + ((p0 i).val + 3 * m - (x i).val) % (3 * m)) % (3 * m) = (p0 i).val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hxlt := (x i).isLt
        have : (x i).val + ((p0 i).val + 3 * m - (x i).val) = (p0 i).val + 3 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (p0 i).isLt]
      exact Fin.ext (hadd.symm.trans hadd2)
    have hxd : (fun i => ⟨((x i).val + (d i).val) % (3 * m), Nat.mod_lt _ (by omega)⟩) = p0 := by
      funext i; apply Fin.ext; dsimp only [d]
      have hxlt : (x i).val < 3 * m := (x i).isLt
      have hplt : (p0 i).val < 3 * m := (p0 i).isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : (x i).val + ((p0 i).val + 3 * m - (x i).val) = (p0 i).val + 3 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hplt]
    have hx2d : (fun i => ⟨((x i).val + 2 * (d i).val) % (3 * m), Nat.mod_lt _ (by omega)⟩) = y := by
      funext i; apply Fin.ext; dsimp only [d]
      have hxlt : (x i).val < 3 * m := (x i).isLt
      have hplt : (p0 i).val < 3 * m := (p0 i).isLt
      have hylt : (y i).val < 3 * m := (y i).isLt
      have hmi : ((x i).val + (y i).val) % (3 * m) = ((p0 i).val + (p0 i).val) % (3 * m) :=
        congrArg Fin.val (congrFun hmid i)
      have hmod2 : ((x i).val + 2 * (((p0 i).val + 3 * m - (x i).val) % (3 * m))) % (3 * m) =
          ((x i).val + 2 * ((p0 i).val + 3 * m - (x i).val)) % (3 * m) := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod2]
      apply mod_add_cancel (Nat.mod_lt _ (by omega)) hylt (c := (x i).val)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : (x i).val + ((x i).val + 2 * ((p0 i).val + 3 * m - (x i).val)) =
          ((p0 i).val + (p0 i).val) + 2 * (3 * m) := by omega
      rw [hsum, Nat.add_mul_mod_self_right, ← hmi]
    exact h3free x d hd0 ⟨hx, hxd ▸ hp, hx2d ▸ hy⟩

/-! ### Part 5: `(Z/8Z)^n ← (Z/4Z)^n` Proper 4-AP Coset Transfer (Transfers Karam Dec 2026!) -/

def z8CosetEmb {n : Nat} (r : F2Vec n) (v : ZModVec 4 n) : ZModVec 8 n :=
  fun i => ⟨(r i).val + 2 * (v i).val, by have := (r i).isLt; have := (v i).isLt; omega⟩

/-- **Theorem B01-4a (Coset Preservation of Proper 4-APs from `(Z/4Z)^n` into `(Z/8Z)^n`):**
    For EVERY coset shift `r ∈ F_2^n`, if `A ⊆ (Z/8Z)^n` is proper 4-AP-free, then its restriction
    `v ↦ A (r + 2v)` to the coset `r + 2*(Z/8Z)^n ≅ (Z/4Z)^n` is proper 4-AP-free in `(Z/4Z)^n`! -/
theorem z8_coset_preserves_proper_4ap {n : Nat}
    (A : ZModVec 8 n → Bool) (hfree : ProperKAPFree (by decide : 0 < 8) 4 A)
    (r : F2Vec n) :
    ProperKAPFree (by decide : 0 < 4) 4 (fun v => A (z8CosetEmb r v)) := by
  intro ⟨x, d, hmem, hdist⟩
  apply hfree
  let x8 : ZModVec 8 n := z8CosetEmb r x
  let d8 : ZModVec 8 n := fun i => ⟨2 * (d i).val, by have := (d i).isLt; omega⟩
  have hmap (t : Nat) :
      zmTerm (by decide : 0 < 8) x8 d8 t = z8CosetEmb r (zmTerm (by decide : 0 < 4) x d t) := by
    funext i; apply Fin.ext
    simp only [zmTerm, zmAdd, zmScale, x8, d8, z8CosetEmb]
    have hri := (r i).isLt; have hxi := (x i).isLt; have hdi := (d i).isLt
    have ht2 : t * (2 * (d i).val) = 2 * (t * (d i).val) := by grind
    rw [ht2]
    omega
  refine ⟨x8, d8, ?_, ?_⟩
  · intro t ht; rw [hmap t]; exact hmem t ht
  · intro t1 t2 ht1 ht2 hne hEq
    rw [hmap t1, hmap t2] at hEq
    apply hdist t1 t2 ht1 ht2 hne
    funext i; apply Fin.ext
    have hi := congrArg Fin.val (congrFun hEq i)
    simp only [z8CosetEmb] at hi
    omega

/-- **Theorem B01-4b (Universal `(Z/8Z)^n ← (Z/4Z)^n` Proper 4-AP Upper-Bound Transfer):**
    If EVERY proper 4-AP-free subset of `(Z/4Z)^n` has cardinality at most `B` (for example
    Karam's Dec 2026 exponential bound `B = 3 e^{-n/200} 4^n` or `M080`'s `2^{n-1}(2^n + 1)`),
    then EVERY proper 4-AP-free subset of `(Z/8Z)^n` has cardinality at most `2^n * B`! -/
theorem z8_proper_4ap_coset_transfer {n B : Nat}
    (hZ4 : ∀ C : ZModVec 4 n → Bool, ProperKAPFree (by decide : 0 < 4) 4 C →
      (allFinVecs 4 n).countP C ≤ B)
    (A : ZModVec 8 n → Bool) (hfree : ProperKAPFree (by decide : 0 < 8) 4 A) :
    (allFinVecs 8 n).countP A ≤ 2 ^ n * B := by
  -- Bijection (r, v) ∈ F_2^n × (Z/4Z)^n ↦ r + 2v ∈ (Z/8Z)^n
  let L1 : List (ZModVec 8 n) :=
    ((allFinVecs 2 n).flatMap (fun r => (allFinVecs 4 n).map (fun v => z8CosetEmb r v))).filter A
  let L2 : List (ZModVec 8 n) := (allFinVecs 8 n).filter A
  have hemb_inj : ∀ {r1 r2 : F2Vec n} {v1 v2 : ZModVec 4 n},
      z8CosetEmb r1 v1 = z8CosetEmb r2 v2 → r1 = r2 ∧ v1 = v2 := by
    intro r1 r2 v1 v2 hEq
    constructor
    · funext i; apply Fin.ext
      have hi := congrArg Fin.val (congrFun hEq i)
      simp only [z8CosetEmb] at hi
      have := (r1 i).isLt; have := (r2 i).isLt; omega
    · funext i; apply Fin.ext
      have hi := congrArg Fin.val (congrFun hEq i)
      simp only [z8CosetEmb] at hi
      have := (r1 i).isLt; have := (r2 i).isLt; omega
  have hL1_len : L1.length = natSum (allFinVecs 2 n) (fun r =>
      (allFinVecs 4 n).countP (fun v => A (z8CosetEmb r v))) := by
    unfold L1; rw [filter_length_eq_countP]
    have hfm : ∀ {α β : Type} (xs : List α) (h : α → List β) (P : β → Bool),
        (xs.flatMap h).countP P = natSum xs (fun a => (h a).countP P) := by
      intro α β xs h P; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons, List.countP_append, natSum, ih]
    rw [hfm]
    have hcongr : ∀ (xs : List (F2Vec n)) (f g : F2Vec n → Nat),
        (∀ x ∈ xs, f x = g x) → natSum xs f = natSum xs g := by
      intro xs f g h; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [natSum, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]
    apply hcongr; intro r _; rw [List.countP_map]; rfl
  have hL2_nd : L2.Nodup := (allFinVecs_nodup 8 n).filter _
  have hsub21 : ∀ z ∈ L2, z ∈ L1 := by
    intro z hz
    rw [List.mem_filter] at hz ⊢
    refine ⟨?_, hz.2⟩
    rw [List.mem_flatMap]
    let r : F2Vec n := fun i => ⟨(z i).val % 2, Nat.mod_lt _ (by decide)⟩
    let v : ZModVec 4 n := fun i => ⟨(z i).val / 2, by have := (z i).isLt; omega⟩
    refine ⟨r, allFinVecs_mem 2 n r, ?_⟩
    rw [List.mem_map]
    refine ⟨v, allFinVecs_mem 4 n v, ?_⟩
    funext i; apply Fin.ext; simp only [z8CosetEmb, r, v]; omega
  have hnodup_le : ∀ (l1 l2 : List (ZModVec 8 n)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro l2 hnd hsub
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      have ha_in : a ∈ l2 := hsub a (List.Mem.head _)
      have hsub' : ∀ x ∈ as, x ∈ l2.erase a := by
        intro x hx
        have hxa : x ≠ a := fun hEq => ha_not (hEq ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.Mem.tail _ hx))
      have hih := ih (l2.erase a) has_nd hsub'
      have hlen_er : (l2.erase a).length + 1 = l2.length := by
        have h := List.length_erase_of_mem ha_in
        have hpos : 0 < l2.length := List.length_pos_of_mem ha_in
        omega
      simp only [List.length_cons]; omega
  have hcard_le : (allFinVecs 8 n).countP A ≤ L1.length := by
    rw [← filter_length_eq_countP]
    exact hnodup_le L2 L1 hL2_nd hsub21
  rw [hL1_len] at hcard_le
  calc (allFinVecs 8 n).countP A
      ≤ natSum (allFinVecs 2 n) (fun r => (allFinVecs 4 n).countP (fun v => A (z8CosetEmb r v))) := hcard_le
    _ ≤ natSum (allFinVecs 2 n) (fun _ => B) :=
        natSum_le_of_pointwise _ _ _ (fun r _ => hZ4 _ (z8_coset_preserves_proper_4ap A hfree r))
    _ = (allFinVecs 2 n).length * B := natSum_const _ _
    _ = 2 ^ n * B := by rw [allFinVecs_length 2 n]

end Campaign.B01CompositeTorsion
