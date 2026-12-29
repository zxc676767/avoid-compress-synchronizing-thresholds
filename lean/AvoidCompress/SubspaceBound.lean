module

public import AvoidCompress.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear-Algebraic Subspace Stabilization Bound (`n - |A|`)

Formal proof of Szykuła's avoid-or-compress lemma (Lemma 3 of *EPTCS* 451, 2026,
rephrased from Lemma 1 of *STACS* 2018):
In any `n`-state semiautomaton `M = (Q, Sigma, step)`, for any nonempty `A ⊂ S ⊆ Q`,
if at least one state of `A` is avoidable from `Q` (or if `M` is synchronizing),
there exists a word `w` of length at most `n - |A|` such that either `¬(A ⊆ δ(S, w))`
or `|δ(S, w)| < |S|`.
-/

namespace AvoidCompress

open scoped BigOperators

namespace Semiautomaton

section SubspaceBound

variable {Q Sigma : Type*} [Fintype Q] [DecidableEq Q]

/-- Indicator vector of a state subset `T : Finset Q` in `Q → ℚ`. -/
def indVec (T : Finset Q) : Q → ℚ :=
  fun q => if q ∈ T then 1 else 0

theorem sum_indVec (T : Finset Q) : (∑ q : Q, indVec T q) = (T.card : ℚ) := by
  simp [indVec]

/-- Pushforward linear operator of a single letter `c : Sigma` on `Q → ℚ`. -/
def pushLetter (M : Semiautomaton Q Sigma) (c : Sigma) : (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun v x := ∑ q ∈ Finset.univ.filter (fun q => M.step q c = x), v q
  map_add' u v := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' r v := by
    ext x
    simp [Finset.mul_sum]

/-- Pushforward preserves total coordinate sum. -/
theorem sum_pushLetter (M : Semiautomaton Q Sigma) (c : Sigma) (v : Q → ℚ) :
    (∑ x : Q, M.pushLetter c v x) = ∑ q : Q, v q := by
  dsimp [pushLetter]
  simpa using (Finset.sum_fiberwise (s := Finset.univ) (g := fun q => M.step q c) (f := v))

/-- Support of `pushLetter c v` is contained in the letter image of the support of `v`. -/
theorem pushLetter_eq_zero_of_notMem_image (M : Semiautomaton Q Sigma) (c : Sigma)
    (T : Finset Q) (v : Q → ℚ) (hv : ∀ q, q ∉ T → v q = 0)
    {y : Q} (hy : y ∉ T.image (fun q => M.step q c)) :
    M.pushLetter c v y = 0 := by
  dsimp [pushLetter]
  apply Finset.sum_eq_zero
  intro q hq
  rw [Finset.mem_filter] at hq
  apply hv q
  intro hqT
  apply hy
  rw [Finset.mem_image]
  exact ⟨q, hqT, hq.2⟩

/-- Pushforward of an indicator vector agrees with the image indicator vector whenever `c`
does not compress `T`. -/
theorem pushLetter_indVec_of_no_compress (M : Semiautomaton Q Sigma) (T : Finset Q)
    (c : Sigma) (hnc : (M.evalSet T [c]).card = T.card) :
    M.pushLetter c (indVec T) = indVec (M.evalSet T [c]) := by
  have hinj : Set.InjOn (fun q => M.step q c) (T : Set Q) := by
    rw [evalSet_singleton] at hnc
    exact Finset.injOn_of_card_image_eq hnc
  ext x
  dsimp [pushLetter, indVec]
  have h_rewrite_sum :
      (∑ q ∈ Finset.univ.filter (fun q => M.step q c = x), (if q ∈ T then (1 : ℚ) else 0)) =
      ((T.filter (fun q => M.step q c = x)).card : ℚ) := by
    rw [← Finset.sum_filter]
    have hEq : (Finset.univ.filter (fun q => M.step q c = x)).filter (fun q => q ∈ T) =
        T.filter (fun q => M.step q c = x) := by
      ext q
      simp [and_comm]
    rw [hEq]
    simp
  rw [h_rewrite_sum]
  by_cases hx : x ∈ M.evalSet T [c]
  · simp only [hx, ↓reduceIte]
    rcases mem_evalSet M T [c] x |>.mp hx with ⟨q₀, hq₀, hstep₀⟩
    rw [eval_singleton] at hstep₀
    have hsing : T.filter (fun q => M.step q c = x) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hsq⟩
        exact hinj hq hq₀ (hsq.trans hstep₀.symm)
      · rintro rfl
        exact ⟨hq₀, hstep₀⟩
    rw [hsing]
    simp
  · simp only [hx, ↓reduceIte]
    have hemp : T.filter (fun q => M.step q c = x) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hq hsq
      apply hx
      rw [mem_evalSet]
      exact ⟨q, hq, by simpa using hsq⟩
    rw [hemp]
    simp

/-- Iterated pushforward along a word `w : List Sigma`. -/
def pushWord (M : Semiautomaton Q Sigma) : List Sigma → ((Q → ℚ) →ₗ[ℚ] (Q → ℚ))
  | [] => LinearMap.id
  | c :: w => (M.pushWord w).comp (M.pushLetter c)

theorem sum_pushWord (M : Semiautomaton Q Sigma) :
    ∀ (w : List Sigma) (v : Q → ℚ), (∑ x : Q, M.pushWord w v x) = ∑ q : Q, v q
  | [], _ => rfl
  | c :: w, v => by
      simp only [pushWord, LinearMap.comp_apply]
      rw [sum_pushWord M w (M.pushLetter c v), sum_pushLetter]

theorem pushWord_eq_zero_of_notMem_evalSet (M : Semiautomaton Q Sigma) :
    ∀ (w : List Sigma) (T : Finset Q) (v : Q → ℚ),
      (∀ q, q ∉ T → v q = 0) → ∀ x, x ∉ M.evalSet T w → M.pushWord w v x = 0
  | [], T, v, hv, x, hx => by
      simp only [evalSet_nil] at hx
      exact hv x hx
  | c :: w, T, v, hv, x, hx => by
      simp only [pushWord, LinearMap.comp_apply]
      rw [evalSet_cons] at hx
      refine pushWord_eq_zero_of_notMem_evalSet M w (T.image (fun q => M.step q c))
        (M.pushLetter c v) ?_ x hx
      intro y hy
      exact M.pushLetter_eq_zero_of_notMem_image c T v hv hy

/-- Constraint map `Φ_{S, A} : (Q → ℚ) →ₗ[ℚ] (A → ℚ)` vanishing on all indicator vectors of
`s`-subsets containing `A`. -/
def avoidConstraintMap (S A : Finset Q) : (Q → ℚ) →ₗ[ℚ] ({a // a ∈ A} → ℚ) where
  toFun v a := (S.card : ℚ) * v a.1 - ∑ x : Q, v x
  map_add' u v := by
    ext a
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

theorem indVec_mem_ker_avoidConstraintMap {S A T : Finset Q}
    (hcard : T.card = S.card) (hsub : A ⊆ T) :
    indVec T ∈ LinearMap.ker (avoidConstraintMap S A) := by
  rw [LinearMap.mem_ker]
  ext ⟨a, ha⟩
  simp only [avoidConstraintMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [sum_indVec, hcard]
  have haT : a ∈ T := hsub ha
  simp [indVec, haT]

theorem avoidConstraintMap_surjective {S A : Finset Q}
    (hScard : 0 < S.card) (hproper : ∃ b₀ : Q, b₀ ∉ A) :
    Function.Surjective (avoidConstraintMap S A) := by
  rcases hproper with ⟨b₀, hb₀⟩
  intro y
  have hS0 : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let sA : ℚ := ∑ a : {x // x ∈ A}, y a / (S.card : ℚ)
  let w : Q → ℚ := fun q =>
    if hq : q ∈ A then y ⟨q, hq⟩ / (S.card : ℚ)
    else if q = b₀ then -sA
    else 0
  refine ⟨w, ?_⟩
  have hsumA : (∑ q ∈ A, w q) = sA := by
    have h1 : (∑ q ∈ A, w q) = ∑ a ∈ A.attach, w a.1 := (Finset.sum_attach A w).symm
    rw [h1]
    have h2 : (∑ a ∈ A.attach, w a.1) = ∑ a : {x // x ∈ A}, w a.1 := rfl
    rw [h2]
    apply Finset.sum_congr rfl
    intro a _
    simp [w, a.2]
  have hsumCompl : (∑ q ∈ Finset.univ \ A, w q) = -sA := by
    have hb_mem : b₀ ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b₀, hb₀⟩
    rw [← Finset.add_sum_erase _ _ hb_mem]
    have hrest : (∑ q ∈ (Finset.univ \ A).erase b₀, w q) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hne : q ≠ b₀ := (Finset.mem_erase.mp hq).1
      have hnotA : q ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).2
      simp [w, hnotA, hne]
    rw [hrest, add_zero]
    simp [w, hb₀]
  have hsumAll : (∑ q : Q, w q) = 0 := by
    have hsplit : (∑ q : Q, w q) = (∑ q ∈ A, w q) + (∑ q ∈ Finset.univ \ A, w q) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right]
      congr 1
      ext q
      simp
    rw [hsplit, hsumA, hsumCompl, add_neg_cancel]
  ext a
  simp only [avoidConstraintMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsumAll, sub_zero]
  have hwa : w a.1 = y a / (S.card : ℚ) := by simp [w, a.2]
  rw [hwa, mul_div_cancel₀ _ hS0]

theorem finrank_ker_avoidConstraintMap {S A : Finset Q}
    (hScard : 0 < S.card) (hproper : ∃ b₀ : Q, b₀ ∉ A) :
    Module.finrank ℚ (LinearMap.ker (avoidConstraintMap S A)) = Fintype.card Q - A.card := by
  have hsurj := avoidConstraintMap_surjective (S := S) (A := A) hScard hproper
  have hrange : LinearMap.range (avoidConstraintMap S A) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (avoidConstraintMap S A)
  rw [hrange, finrank_top] at hrn
  have hdom : Module.finrank ℚ (Q → ℚ) = Fintype.card Q := Module.finrank_pi ℚ
  have hcod : Module.finrank ℚ ({a // a ∈ A} → ℚ) = A.card := by
    rw [Module.finrank_pi ℚ, Fintype.card_coe]
  omega

/-- Monotone integer sequence stabilization lemma. -/
private theorem exists_stabilizing_step :
    ∀ (k : ℕ) (g : ℕ → ℕ),
      1 ≤ g 0 → (∀ i < k, g i ≤ g (i + 1)) → g k ≤ k → ∃ i < k, g i = g (i + 1)
  | 0, g, hg0, _, hgk => by omega
  | k + 1, g, hg0, hmono, hgk => by
      by_cases heq : g k = g (k + 1)
      · exact ⟨k, Nat.lt_succ_self k, heq⟩
      · have hlt : g k < g (k + 1) := lt_of_le_of_ne (hmono k (Nat.lt_succ_self k)) heq
        have hgk' : g k ≤ k := by omega
        rcases exists_stabilizing_step k g hg0 (fun i hi => hmono i (Nat.lt_succ_of_lt hi)) hgk'
          with ⟨i, hi, hgi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hgi⟩

/-- **Theorem 1(i) (Szykuła's Linear-Algebraic Subspace Bound)**:
In any `n`-state semiautomaton `M`, for any `A ⊂ S ⊆ Q` with `A.Nonempty` and
`M.HasAvoidableState A`, there exists a word `w` of length at most `n - |A|` that either
avoids `A` from `S` or compresses `S`. -/
theorem subspace_avoid_or_compress_bound (M : Semiautomaton Q Sigma)
    {S A : Finset Q} (hAne : A.Nonempty) (hAS : A ⊂ S)
    (havoid : M.HasAvoidableState A) :
    ∃ w : List Sigma, w.length ≤ Fintype.card Q - A.card ∧ M.AvoidsOrCompresses S A w := by
  by_contra hcontra
  push Not at hcontra
  let k := Fintype.card Q - A.card
  have hkeep : ∀ w : List Sigma, w.length ≤ k →
      A ⊆ M.evalSet S w ∧ (M.evalSet S w).card = S.card := by
    intro w hw
    have hnot : ¬ M.AvoidsOrCompresses S A w := hcontra w hw
    unfold AvoidsOrCompresses at hnot
    push Not at hnot
    exact ⟨hnot.1, le_antisymm (M.card_evalSet_le S w) hnot.2⟩
  have hScard : 0 < S.card := by
    rcases hAne with ⟨a₀, ha₀⟩
    exact Finset.card_pos.mpr ⟨a₀, hAS.1 ha₀⟩
  have hproper : ∃ b₀ : Q, b₀ ∉ A := by
    rcases Finset.exists_of_ssubset hAS with ⟨b₀, _, hb₀⟩
    exact ⟨b₀, hb₀⟩
  let W : ℕ → Set (Q → ℚ) := fun i =>
    { v | ∃ w : List Sigma, w.length ≤ i ∧ v = indVec (M.evalSet S w) }
  let V : ℕ → Submodule ℚ (Q → ℚ) := fun i => Submodule.span ℚ (W i)
  have hW_mono : ∀ {i j : ℕ}, i ≤ j → W i ⊆ W j := by
    intro i j hij v ⟨w, hw, hv⟩
    exact ⟨w, hw.trans hij, hv⟩
  have hV_mono : ∀ {i j : ℕ}, i ≤ j → V i ≤ V j :=
    fun hij => Submodule.span_mono (hW_mono hij)
  have hVk_le_ker : V k ≤ LinearMap.ker (avoidConstraintMap S A) := by
    rw [Submodule.span_le]
    rintro v ⟨w, hw, rfl⟩
    rcases hkeep w hw with ⟨hsub, hcard⟩
    exact indVec_mem_ker_avoidConstraintMap hcard hsub
  have hv0_ne : indVec S ≠ 0 := by
    rcases Finset.card_pos.mp hScard with ⟨s₀, hs₀⟩
    intro h0
    have hs := congr_fun h0 s₀
    simp [indVec, hs₀] at hs
  have hv0_mem : indVec S ∈ V 0 :=
    Submodule.subset_span ⟨[], by simp, by simp⟩
  have hrank0 : 1 ≤ Module.finrank ℚ (V 0) := by
    by_contra h0
    have hzero : Module.finrank ℚ (V 0) = 0 := by omega
    have hbot : V 0 = ⊥ := Submodule.finrank_eq_zero.mp hzero
    rw [hbot, Submodule.mem_bot] at hv0_mem
    exact hv0_ne hv0_mem
  have hrank_k : Module.finrank ℚ (V k) ≤ k := by
    calc
      Module.finrank ℚ (V k) ≤ Module.finrank ℚ (LinearMap.ker (avoidConstraintMap S A)) :=
        Submodule.finrank_mono hVk_le_ker
      _ = k := finrank_ker_avoidConstraintMap hScard hproper
  rcases exists_stabilizing_step k (fun i => Module.finrank ℚ (V i)) hrank0
    (fun i _ => Submodule.finrank_mono (hV_mono (Nat.le_succ i))) hrank_k with ⟨i, hik, hfi⟩
  have hVi_eq : V i = V (i + 1) :=
    Submodule.eq_of_le_of_finrank_eq (hV_mono (Nat.le_succ i)) hfi
  have hVi_inv : ∀ (c : Sigma), ∀ u ∈ V i, M.pushLetter c u ∈ V i := by
    intro c u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨w, hw, rfl⟩
      have hlen : (w ++ [c]).length ≤ k := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hnc : (M.evalSet (M.evalSet S w) [c]).card = (M.evalSet S w).card := by
        rw [← evalSet_append]
        exact ((hkeep (w ++ [c]) hlen).2).trans ((hkeep w (hw.trans (Nat.le_of_lt hik))).2).symm
      rw [M.pushLetter_indVec_of_no_compress _ c hnc, ← evalSet_append]
      rw [hVi_eq]
      apply Submodule.subset_span
      refine ⟨w ++ [c], ?_, rfl⟩
      simp only [List.length_append, List.length_singleton]
      omega
    · simp only [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ r hx
  have hVi_word : ∀ (w : List Sigma), ∀ u ∈ V i, M.pushWord w u ∈ V i := by
    intro w
    induction w with
    | nil =>
        intro u hu
        simpa [pushWord] using hu
    | cons c w ih =>
        intro u hu
        simp only [pushWord, LinearMap.comp_apply]
        exact ih _ (hVi_inv c u hu)
  rcases havoid with ⟨q₀, hq₀A, w₀, hw₀⟩
  have hmem_ker : M.pushWord w₀ (indVec S) ∈ LinearMap.ker (avoidConstraintMap S A) :=
    (hV_mono (Nat.le_of_lt hik)).trans hVk_le_ker
      (hVi_word w₀ (indVec S) ((hV_mono (Nat.zero_le i)) hv0_mem))
  have hval_q0 : M.pushWord w₀ (indVec S) q₀ = 0 := by
    refine M.pushWord_eq_zero_of_notMem_evalSet w₀ Finset.univ (indVec S) ?_ q₀ hw₀
    intro q hq
    exact False.elim (hq (Finset.mem_univ q))
  have hsum_w0 : (∑ x : Q, M.pushWord w₀ (indVec S) x) = (S.card : ℚ) := by
    rw [M.sum_pushWord, sum_indVec]
  rw [LinearMap.mem_ker] at hmem_ker
  have hcoord := congr_fun hmem_ker ⟨q₀, hq₀A⟩
  simp only [avoidConstraintMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcoord
  rw [hval_q0, hsum_w0, mul_zero, zero_sub, neg_eq_zero] at hcoord
  have hS0 : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hS0 hcoord

omit [DecidableEq Q] in
/-- Simple-path bound via pigeonhole loop pruning. -/
private theorem exists_short_path_to_target (M : Semiautomaton Q Sigma) (p z : Q)
    (hw_ex : ∃ w : List Sigma, M.eval p w = z) :
    ∃ w : List Sigma, w.length ≤ Fintype.card Q - 1 ∧ M.eval p w = z := by
  classical
  let P : ℕ → Prop := fun L => ∃ w : List Sigma, w.length = L ∧ M.eval p w = z
  have hP : ∃ L, P L := by
    rcases hw_ex with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  let L₀ := Nat.find hP
  rcases Nat.find_spec hP with ⟨w₀, hlen₀, heval₀⟩
  refine ⟨w₀, ?_, heval₀⟩
  by_contra hgt
  have hL_ge : Fintype.card Q ≤ L₀ := by omega
  let f : Fin (L₀ + 1) → Q := fun idx => M.eval p (w₀.take idx.1)
  have hcard_lt : Fintype.card Q < Fintype.card (Fin (L₀ + 1)) := by
    rw [Fintype.card_fin]
    omega
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard_lt with ⟨i, j, hij, hfij⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · have hji : j.1 < i.1 := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hij (Fin.ext h.symm))
    exact this j i hij.symm hfij.symm hji
  let w' := w₀.take i.1 ++ w₀.drop j.1
  have heval' : M.eval p w' = z := by
    rw [eval_append]
    have h1 : M.eval p (w₀.take i.1) = M.eval p (w₀.take j.1) := hfij
    rw [h1, ← eval_append, List.take_append_drop, heval₀]
  have hlen' : w'.length < L₀ := by
    have hi_le : i.1 ≤ w₀.length := by omega
    simp [w', List.length_append, List.length_take, List.length_drop, min_eq_left hi_le]
    omega
  exact Nat.find_min hP hlen' ⟨w', rfl, heval'⟩

/-- **Synchronizing Subspace Bound (`≤ n - |A|`)**:
In ANY synchronizing `n`-state semiautomaton `M` (even with a universal sink state),
every `∅ ≠ A ⊂ S ⊆ Q` admits an avoid-or-compress word of length at most `n - |A|`. -/
theorem sync_avoid_or_compress_subspace_bound (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) {S A : Finset Q} (hAne : A.Nonempty) (hAS : A ⊂ S) :
    ∃ w : List Sigma, w.length ≤ Fintype.card Q - A.card ∧ M.AvoidsOrCompresses S A w := by
  by_cases hav : M.HasAvoidableState A
  · exact M.subspace_avoid_or_compress_bound hAne hAS hav
  · rcases hsync with ⟨w₀, hw₀⟩
    rcases hAne with ⟨z, hzA⟩
    have hz_in_all : ∀ w : List Sigma, z ∈ M.evalSet Finset.univ w := by
      intro w
      by_contra hnot
      exact hav ⟨z, hzA, w, hnot⟩
    have hA_sing : A = {z} := by
      ext a
      simp only [Finset.mem_singleton]
      constructor
      · intro ha
        have ha_mem : a ∈ M.evalSet Finset.univ w₀ := by
          by_contra hnot
          exact hav ⟨a, ha, w₀, hnot⟩
        exact Finset.card_le_one.mp hw₀ a ha_mem z (hz_in_all w₀)
      · rintro rfl
        exact hzA
    have hz_sink : ∀ c : Sigma, M.step z c = z := by
      intro c
      have hsub : M.evalSet Finset.univ (w₀ ++ [c]) ⊆ {M.step z c} := by
        intro x hx
        rw [evalSet_append, mem_evalSet] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hyz : y = z := Finset.card_le_one.mp hw₀ y hy z (hz_in_all w₀)
        subst hyz
        simp
      have hz_mem := hsub (hz_in_all (w₀ ++ [c]))
      rw [Finset.mem_singleton] at hz_mem
      exact hz_mem.symm
    have hz_eval : ∀ w : List Sigma, M.eval z w = z := by
      intro w
      induction w with
      | nil => rfl
      | cons c w ih =>
          rw [eval_cons, hz_sink c, ih]
    rcases Finset.exists_of_ssubset hAS with ⟨p, hpS, hpA⟩
    have hpz : p ≠ z := by
      intro h
      apply hpA
      rw [hA_sing, Finset.mem_singleton]
      exact h
    have hp_reach : ∃ w : List Sigma, M.eval p w = z := by
      refine ⟨w₀, ?_⟩
      have hp_mem : M.eval p w₀ ∈ M.evalSet Finset.univ w₀ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ p)
      exact Finset.card_le_one.mp hw₀ _ hp_mem z (hz_in_all w₀)
    rcases exists_short_path_to_target M p z hp_reach with ⟨w₁, hlen₁, heval₁⟩
    refine ⟨w₁, ?_, Or.inr ?_⟩
    · have hAcard : A.card = 1 := by rw [hA_sing]; simp
      omega
    · refine M.card_evalSet_lt_of_merge hpS (hAS.1 hzA) hpz ?_
      rw [heval₁, hz_eval w₁]

end SubspaceBound

end Semiautomaton

end AvoidCompress

end
