module

public import AvoidCompress.CorankThree
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

/-!
# Exact Integer-Valued Extremal Functions `tau`, `resetThreshold`, `fSc2`, `fSync`, `fGen`

This module eliminates any semantic gap between the relational formulations and the literal
`ℕ`-valued mathematical functions of Section 1.1 and Section 1.2 of `main.tex`:

1. **`Semiautomaton.tau`** (`τ_M(S, A) ∈ ℕ`, Equation (1.2)) and **`Semiautomaton.resetThreshold`**
   (`rt(M) ∈ ℕ`), defined via `Nat.find` with bidirectional `≤` / `≥` characterization lemmas and
   Corollary 1.4 (`resetThreshold_le_pin_frankl`).
2. **`fSc2`, `fSync`, `fGen : ℕ → ℕ → ℕ → ℕ`**, defined via `sSup` on `Set ℕ`, together with:
   - Universe-polymorphic universality over arbitrary finite state types `Q : Type u`
     (`Fintype.card Q = n`) and arbitrary (even infinite!) alphabets `Sigma : Type v` via
     realized transition-function compression into `Fin n → Fin n` (`tau_le_fGen`, `tau_le_fSync`,
     `tau_le_fSc2`);
   - Monotonicity inequalities `fSc2_le_fSync` and `fSc2_le_fGen`;
   - Master bridge theorems converting `IsTightAvoidCompressThreshold` and
     `IsTightUniversalAvoidCompressThreshold` directly into literal function equalities.
3. **Literal Function Statements of All Main Theorems (Theorems 1.3–1.9 & Corollary 1.4)**:
   `fGen_le_sub`, `fSync_le_min_frankl`, `resetThreshold_le_pin_frankl`, `corank_zero_f_eq`,
   `corank_one_f_eq`, `corank_two_f_eq`, `gap_one_f_eq`, `gap_two_f_eq`, `gap_three_f_eq`,
   `corank_three_f_eq_le_nine`, `corank_three_f_sandwich_ge_ten`,
   `complete_classification_f_eq_le_eight`, and `complete_classification_f_eq_le_nine`.
-/

namespace AvoidCompress

/-! ## Elementary `sSup` Helpers on `Set ℕ` -/

private theorem nat_sSup_le {E : Set ℕ} {B : ℕ} (h : ∀ x ∈ E, x ≤ B) : sSup E ≤ B := by
  by_cases hne : E.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ## Exact Threshold Functions `Semiautomaton.tau` and `Semiautomaton.resetThreshold` -/

namespace Semiautomaton

section ThresholdDefs

variable {Q : Type*} {Sigma : Type*}

theorem tau_ex_len [DecidableEq Q] (M : Semiautomaton Q Sigma) (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) :
    ∃ L : ℕ, ∃ w : List Sigma, w.length = L ∧ M.AvoidsOrCompresses S A w :=
  let ⟨w, hw⟩ := h; ⟨w.length, w, rfl, hw⟩

/-- The avoid-or-compress threshold `τ_M(S, A)` (Equation (1.2) of `main.tex`): minimum word length
`L` such that some `w : List Sigma` of length `L` avoids `A` from `S` or compresses `S`. -/
noncomputable def tau [DecidableEq Q] (M : Semiautomaton Q Sigma) (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) : ℕ :=
  @Nat.find (fun L => ∃ w : List Sigma, w.length = L ∧ M.AvoidsOrCompresses S A w)
    (Classical.decPred _) (M.tau_ex_len S A h)

theorem tau_spec [DecidableEq Q] (M : Semiautomaton Q Sigma) (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) :
    ∃ w : List Sigma, w.length = M.tau S A h ∧ M.AvoidsOrCompresses S A w :=
  @Nat.find_spec (fun L => ∃ w : List Sigma, w.length = L ∧ M.AvoidsOrCompresses S A w)
    (Classical.decPred _) (M.tau_ex_len S A h)

theorem tau_le_of_word [DecidableEq Q] (M : Semiautomaton Q Sigma) (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w)
    {w : List Sigma} (hw : M.AvoidsOrCompresses S A w) :
    M.tau S A h ≤ w.length :=
  @Nat.find_min' (fun L => ∃ w : List Sigma, w.length = L ∧ M.AvoidsOrCompresses S A w)
    (Classical.decPred _) (M.tau_ex_len S A h) w.length ⟨w, rfl, hw⟩

theorem tau_le_iff [DecidableEq Q] (M : Semiautomaton Q Sigma) (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) (B : ℕ) :
    M.tau S A h ≤ B ↔ ∃ w : List Sigma, w.length ≤ B ∧ M.AvoidsOrCompresses S A w := by
  constructor
  · intro hle
    rcases M.tau_spec S A h with ⟨w, hlen, hw⟩
    exact ⟨w, hlen.le.trans hle, hw⟩
  · rintro ⟨w, hlen, hw⟩
    exact (M.tau_le_of_word S A h hw).trans hlen

theorem le_tau_iff [DecidableEq Q] (M : Semiautomaton Q Sigma) (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) (B : ℕ) :
    B ≤ M.tau S A h ↔ ∀ w : List Sigma, w.length < B → ¬ M.AvoidsOrCompresses S A w := by
  constructor
  · intro hle w hw_lt hav
    have h1 := M.tau_le_of_word S A h hav
    omega
  · intro hall
    by_contra hnot
    rcases M.tau_spec S A h with ⟨w, hlen, hw⟩
    exact hall w (by omega) hw

/-- Whenever `M.HasAvoidableState A`, an avoid-or-compress word exists for `(S, A)`. -/
theorem exists_avoidsOrCompresses_of_hasAvoidable [Fintype Q] [DecidableEq Q]
    (M : Semiautomaton Q Sigma) {S A : Finset Q} (hav : M.HasAvoidableState A) :
    ∃ w : List Sigma, M.AvoidsOrCompresses S A w := by
  rcases hav with ⟨q₀, hq₀A, w₀, hw₀⟩
  refine ⟨w₀, Or.inl ?_⟩
  intro hsub
  exact hw₀ (M.evalSet_mono (Finset.subset_univ S) w₀ (hsub hq₀A))

/-- Whenever `M` is synchronizing and `∅ ≠ A ⊂ S`, an avoid-or-compress word exists for `(S, A)`. -/
theorem exists_avoidsOrCompresses_of_sync [Fintype Q] [DecidableEq Q]
    (M : Semiautomaton Q Sigma) (hsync : M.IsSynchronizing)
    {S A : Finset Q} (hAne : A.Nonempty) (hAS : A ⊂ S) :
    ∃ w : List Sigma, M.AvoidsOrCompresses S A w := by
  rcases M.sync_avoid_or_compress_subspace_bound hsync hAne hAS with ⟨w, _, hw⟩
  exact ⟨w, hw⟩

theorem rt_ex_len [Fintype Q] [DecidableEq Q] (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) :
    ∃ L : ℕ, ∃ w : List Sigma, w.length = L ∧ (M.evalSet Finset.univ w).card ≤ 1 :=
  let ⟨w, hw⟩ := hsync; ⟨w.length, w, rfl, hw⟩

/-- The reset threshold `rt(M)` of a synchronizing automaton `M`: minimum length of a reset word
collapsing `Finset.univ` to cardinality at most `1`. -/
noncomputable def resetThreshold [Fintype Q] [DecidableEq Q] (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) : ℕ :=
  @Nat.find (fun L => ∃ w : List Sigma, w.length = L ∧ (M.evalSet Finset.univ w).card ≤ 1)
    (Classical.decPred _) (M.rt_ex_len hsync)

theorem resetThreshold_spec [Fintype Q] [DecidableEq Q] (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) :
    ∃ w : List Sigma,
      w.length = M.resetThreshold hsync ∧ (M.evalSet Finset.univ w).card ≤ 1 :=
  @Nat.find_spec (fun L => ∃ w : List Sigma, w.length = L ∧ (M.evalSet Finset.univ w).card ≤ 1)
    (Classical.decPred _) (M.rt_ex_len hsync)

theorem resetThreshold_le_iff [Fintype Q] [DecidableEq Q] (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) (B : ℕ) :
    M.resetThreshold hsync ≤ B ↔
      ∃ w : List Sigma, w.length ≤ B ∧ (M.evalSet Finset.univ w).card ≤ 1 := by
  constructor
  · intro hle
    rcases M.resetThreshold_spec hsync with ⟨w, hlen, hw⟩
    exact ⟨w, hlen.le.trans hle, hw⟩
  · rintro ⟨w, hlen, hw⟩
    have hmin :=
      @Nat.find_min' (fun L => ∃ w : List Sigma, w.length = L ∧ (M.evalSet Finset.univ w).card ≤ 1)
        (Classical.decPred _) (M.rt_ex_len hsync) w.length ⟨w, rfl, hw⟩
    exact hmin.trans hlen

/-- **Corollary 1.4 (Pin–Frankl Cubic Reset Threshold Bound in Literal `resetThreshold` Form)**:
For every nonempty synchronizing `n`-state semiautomaton `M`, `rt(M) ≤ C(n + 1, 3)`. -/
theorem resetThreshold_le_pin_frankl [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (M : Semiautomaton Q Sigma) (hsync : M.IsSynchronizing) :
    M.resetThreshold hsync ≤ Nat.choose (Fintype.card Q + 1) 3 := by
  rw [resetThreshold_le_iff]
  exact M.pin_frankl_reset_bound hsync

end ThresholdDefs

/-! ## State & Alphabet Reindexing and Arbitrary-Alphabet Compression -/

section Reindexing

/-- Transport a semiautomaton across a state equivalence `eQ : Q ≃ Q'`. -/
def reindexStates {Q Q' Sigma : Type*} (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') :
    Semiautomaton Q' Sigma where
  step q' c := eQ (M.step (eQ.symm q') c)

/-- Transport a semiautomaton across an alphabet equivalence `eS : Sigma ≃ Sigma'`. -/
def reindexAlphabet {Q Sigma Sigma' : Type*} (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') :
    Semiautomaton Q Sigma' where
  step q c' := M.step q (eS.symm c')

theorem eval_reindexStates {Q Q' Sigma : Type*} (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') :
    ∀ (w : List Sigma) (q : Q), (M.reindexStates eQ).eval (eQ q) w = eQ (M.eval q w)
  | [], q => rfl
  | c :: w, q => by
      simp only [eval_cons, reindexStates, Equiv.symm_apply_apply]
      exact eval_reindexStates M eQ w (M.step q c)

theorem evalSet_reindexStates {Q Q' Sigma : Type*} [DecidableEq Q] [DecidableEq Q']
    (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') (T : Finset Q) (w : List Sigma) :
    (M.reindexStates eQ).evalSet (T.map eQ.toEmbedding) w =
      (M.evalSet T w).map eQ.toEmbedding := by
  ext x'
  simp only [mem_evalSet, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨M.eval q w, ⟨q, hq, rfl⟩, (M.eval_reindexStates eQ w q).symm⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨eQ q, ⟨q, hq, rfl⟩, M.eval_reindexStates eQ w q⟩

private theorem map_univ_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q'] [DecidableEq Q']
    (eQ : Q ≃ Q') :
    (Finset.univ : Finset Q).map eQ.toEmbedding = (Finset.univ : Finset Q') := by
  ext q'
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, iff_true]
  exact ⟨eQ.symm q', eQ.apply_symm_apply q'⟩

theorem avoidsOrCompresses_reindexStates {Q Q' Sigma : Type*} [DecidableEq Q] [DecidableEq Q']
    (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') (S A : Finset Q) (w : List Sigma) :
    (M.reindexStates eQ).AvoidsOrCompresses (S.map eQ.toEmbedding) (A.map eQ.toEmbedding) w ↔
      M.AvoidsOrCompresses S A w := by
  simp only [AvoidsOrCompresses, M.evalSet_reindexStates eQ S w, Finset.card_map,
    Finset.map_subset_map]

theorem tau_reindexStates {Q Q' Sigma : Type*} [DecidableEq Q] [DecidableEq Q']
    (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w)
    (h' : ∃ w : List Sigma,
      (M.reindexStates eQ).AvoidsOrCompresses (S.map eQ.toEmbedding) (A.map eQ.toEmbedding) w) :
    (M.reindexStates eQ).tau (S.map eQ.toEmbedding) (A.map eQ.toEmbedding) h' =
      M.tau S A h := by
  apply le_antisymm
  · rw [tau_le_iff]
    rcases M.tau_spec S A h with ⟨w, hlen, hw⟩
    exact ⟨w, hlen.le, (M.avoidsOrCompresses_reindexStates eQ S A w).mpr hw⟩
  · rw [tau_le_iff]
    rcases (M.reindexStates eQ).tau_spec (S.map eQ.toEmbedding) (A.map eQ.toEmbedding) h'
      with ⟨w, hlen, hw⟩
    exact ⟨w, hlen.le, (M.avoidsOrCompresses_reindexStates eQ S A w).mp hw⟩

theorem isSynchronizing_reindexStates {Q Q' Sigma : Type*}
    [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q']
    (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') (hsync : M.IsSynchronizing) :
    (M.reindexStates eQ).IsSynchronizing := by
  rcases hsync with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [← map_univ_equiv eQ, M.evalSet_reindexStates eQ Finset.univ w, Finset.card_map]
  exact hw

theorem isStronglyConnected_reindexStates {Q Q' Sigma : Type*}
    (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') (hsc : M.IsStronglyConnected) :
    (M.reindexStates eQ).IsStronglyConnected := by
  intro p' q'
  rcases hsc (eQ.symm p') (eQ.symm q') with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  have h1 := M.eval_reindexStates eQ w (eQ.symm p')
  rw [eQ.apply_symm_apply] at h1
  rw [h1, hw, eQ.apply_symm_apply]

theorem hasAvoidableState_reindexStates {Q Q' Sigma : Type*}
    [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q']
    (M : Semiautomaton Q Sigma) (eQ : Q ≃ Q') {A : Finset Q}
    (hav : M.HasAvoidableState A) :
    (M.reindexStates eQ).HasAvoidableState (A.map eQ.toEmbedding) := by
  rcases hav with ⟨q₀, hq₀A, w₀, hw₀⟩
  refine ⟨eQ q₀, Finset.mem_map_of_mem _ hq₀A, w₀, ?_⟩
  rw [← map_univ_equiv eQ, M.evalSet_reindexStates eQ Finset.univ w₀, Finset.mem_map_equiv]
  simpa using hw₀

theorem eval_reindexAlphabet_map {Q Sigma Sigma' : Type*}
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') :
    ∀ (w : List Sigma) (q : Q), (M.reindexAlphabet eS).eval q (w.map eS) = M.eval q w
  | [], _ => rfl
  | c :: w, q => by
      simp only [List.map_cons, eval_cons, reindexAlphabet, Equiv.symm_apply_apply]
      exact eval_reindexAlphabet_map M eS w (M.step q c)

theorem eval_reindexAlphabet_symm_map {Q Sigma Sigma' : Type*}
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') :
    ∀ (w' : List Sigma') (q : Q), M.eval q (w'.map eS.symm) = (M.reindexAlphabet eS).eval q w'
  | [], _ => rfl
  | c' :: w', q => by
      simp only [List.map_cons, eval_cons, reindexAlphabet]
      exact eval_reindexAlphabet_symm_map M eS w' (M.step q (eS.symm c'))

theorem evalSet_reindexAlphabet_map {Q Sigma Sigma' : Type*} [DecidableEq Q]
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') (T : Finset Q) (w : List Sigma) :
    (M.reindexAlphabet eS).evalSet T (w.map eS) = M.evalSet T w := by
  ext x
  simp [mem_evalSet, M.eval_reindexAlphabet_map eS w]

theorem evalSet_reindexAlphabet_symm_map {Q Sigma Sigma' : Type*} [DecidableEq Q]
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') (T : Finset Q) (w' : List Sigma') :
    M.evalSet T (w'.map eS.symm) = (M.reindexAlphabet eS).evalSet T w' := by
  ext x
  simp [mem_evalSet, M.eval_reindexAlphabet_symm_map eS w']

theorem tau_reindexAlphabet {Q Sigma Sigma' : Type*} [DecidableEq Q]
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') (S A : Finset Q)
    (h : ∃ w : List Sigma, M.AvoidsOrCompresses S A w)
    (h' : ∃ w' : List Sigma', (M.reindexAlphabet eS).AvoidsOrCompresses S A w') :
    (M.reindexAlphabet eS).tau S A h' = M.tau S A h := by
  apply le_antisymm
  · rw [tau_le_iff]
    rcases M.tau_spec S A h with ⟨w, hlen, hw⟩
    refine ⟨w.map eS, by simp [hlen], ?_⟩
    simpa [AvoidsOrCompresses, M.evalSet_reindexAlphabet_map eS S w] using hw
  · rw [tau_le_iff]
    rcases (M.reindexAlphabet eS).tau_spec S A h' with ⟨w', hlen', hw'⟩
    refine ⟨w'.map eS.symm, by simp [hlen'], ?_⟩
    simpa [AvoidsOrCompresses, M.evalSet_reindexAlphabet_symm_map eS S w'] using hw'

theorem isSynchronizing_reindexAlphabet {Q Sigma Sigma' : Type*} [Fintype Q] [DecidableEq Q]
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') (hsync : M.IsSynchronizing) :
    (M.reindexAlphabet eS).IsSynchronizing := by
  rcases hsync with ⟨w, hw⟩
  exact ⟨w.map eS, by simpa [M.evalSet_reindexAlphabet_map eS Finset.univ w] using hw⟩

theorem isStronglyConnected_reindexAlphabet {Q Sigma Sigma' : Type*}
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') (hsc : M.IsStronglyConnected) :
    (M.reindexAlphabet eS).IsStronglyConnected := by
  intro p q
  rcases hsc p q with ⟨w, hw⟩
  exact ⟨w.map eS, by simpa [M.eval_reindexAlphabet_map eS w p] using hw⟩

theorem hasAvoidableState_reindexAlphabet {Q Sigma Sigma' : Type*} [Fintype Q] [DecidableEq Q]
    (M : Semiautomaton Q Sigma) (eS : Sigma ≃ Sigma') {A : Finset Q}
    (hav : M.HasAvoidableState A) :
    (M.reindexAlphabet eS).HasAvoidableState A := by
  rcases hav with ⟨q₀, hq₀A, w₀, hw₀⟩
  exact ⟨q₀, hq₀A, w₀.map eS, by simpa [M.evalSet_reindexAlphabet_map eS Finset.univ w₀] using hw₀⟩

/-- Compress an arbitrary (possibly infinite, universe-polymorphic) alphabet `Sigma` on `Fin n`
to a finite alphabet `Fin m` (`m ≤ n^n`) by quotienting letters with identical transition maps. -/
theorem exists_fin_alphabet_iso {n : ℕ} {Sigma : Type*} (M : Semiautomaton (Fin n) Sigma) :
    ∃ (m : ℕ) (M' : Semiautomaton (Fin n) (Fin m)),
      (∀ T : Finset (Fin n), ∀ w : List Sigma,
        ∃ w' : List (Fin m), w'.length = w.length ∧ M'.evalSet T w' = M.evalSet T w) ∧
      (∀ T : Finset (Fin n), ∀ w' : List (Fin m),
        ∃ w : List Sigma, w.length = w'.length ∧ M.evalSet T w = M'.evalSet T w') := by
  classical
  let R : Finset (Fin n → Fin n) :=
    Finset.univ.filter (fun f => ∃ c : Sigma, (fun q => M.step q c) = f)
  let Alpha := { f : Fin n → Fin n // f ∈ R }
  let toAlpha : Sigma → Alpha := fun c =>
    ⟨fun q => M.step q c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, rfl⟩⟩⟩
  let fromAlpha : Alpha → Sigma := fun a =>
    Classical.choose (Finset.mem_filter.mp a.2).2
  have hfrom : ∀ (a : Alpha) (q : Fin n), M.step q (fromAlpha a) = a.1 q := by
    intro a q
    exact congr_fun (Classical.choose_spec (Finset.mem_filter.mp a.2).2) q
  let M_alpha : Semiautomaton (Fin n) Alpha := ⟨fun q a => a.1 q⟩
  have heval_to : ∀ (w : List Sigma) (q : Fin n), M_alpha.eval q (w.map toAlpha) = M.eval q w := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons c w ih =>
        intro q
        simp only [List.map_cons, eval_cons]
        exact ih (M.step q c)
  have heval_from : ∀ (w' : List Alpha) (q : Fin n),
      M.eval q (w'.map fromAlpha) = M_alpha.eval q w' := by
    intro w'
    induction w' with
    | nil => intro _; rfl
    | cons a w' ih =>
        intro q
        simp only [List.map_cons, eval_cons, hfrom a q]
        exact ih (a.1 q)
  let m := Fintype.card Alpha
  let eA : Alpha ≃ Fin m := Fintype.equivFin Alpha
  let M' : Semiautomaton (Fin n) (Fin m) := M_alpha.reindexAlphabet eA
  refine ⟨m, M', ?_, ?_⟩
  · intro T w
    refine ⟨(w.map toAlpha).map eA, by simp, ?_⟩
    rw [M_alpha.evalSet_reindexAlphabet_map eA T (w.map toAlpha)]
    ext x
    simp only [mem_evalSet]
    simp_rw [heval_to w]
  · intro T w'
    refine ⟨(w'.map eA.symm).map fromAlpha, by simp, ?_⟩
    rw [← M_alpha.evalSet_reindexAlphabet_symm_map eA T w']
    ext x
    simp only [mem_evalSet]
    simp_rw [heval_from (w'.map eA.symm)]

end Reindexing

end Semiautomaton

/-! ## Extremal Functions `fSc2`, `fSync`, and `fGen : ℕ → ℕ → ℕ → ℕ` -/

/-- Attained thresholds `τ_M(S, A)` over strongly connected synchronizing binary (`Bool`)
`n`-state automata on `Fin n` with `∅ ≠ A ⊂ S`, `|S| = s`, `|A| = a`. -/
def fSc2Set (n s a : ℕ) : Set ℕ :=
  { t | ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ S.card = s ∧ A.card = a ∧
      ∃ (hsync : M.IsSynchronizing) (hAne : A.Nonempty) (hAS : A ⊂ S),
        t = M.tau S A (M.exists_avoidsOrCompresses_of_sync hsync hAne hAS) }

/-- Extremal function `f_{sc,2}(n, s, a)` (Section 1.1 of `main.tex`). -/
noncomputable def fSc2 (n s a : ℕ) : ℕ :=
  sSup (fSc2Set n s a)

/-- Attained thresholds `τ_M(S, A)` over synchronizing `n`-state automata on `Fin n` over arbitrary
finite alphabets `Fin m` with `∅ ≠ A ⊂ S`, `|S| = s`, `|A| = a`. -/
def fSyncSet (n s a : ℕ) : Set ℕ :=
  { t | ∃ (m : ℕ) (M : Semiautomaton (Fin n) (Fin m)) (S A : Finset (Fin n)),
      S.card = s ∧ A.card = a ∧
      ∃ (hsync : M.IsSynchronizing) (hAne : A.Nonempty) (hAS : A ⊂ S),
        t = M.tau S A (M.exists_avoidsOrCompresses_of_sync hsync hAne hAS) }

/-- Extremal function `f_{sync}(n, s, a)` (Section 1.1 of `main.tex`). -/
noncomputable def fSync (n s a : ℕ) : ℕ :=
  sSup (fSyncSet n s a)

/-- Attained thresholds `τ_M(S, A)` over general `n`-state automata on `Fin n` over arbitrary
finite alphabets `Fin m` with `∅ ≠ A ⊂ S`, `|S| = s`, `|A| = a`, and `M.HasAvoidableState A`. -/
def fGenSet (n s a : ℕ) : Set ℕ :=
  { t | ∃ (m : ℕ) (M : Semiautomaton (Fin n) (Fin m)) (S A : Finset (Fin n)),
      S.card = s ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∃ (hav : M.HasAvoidableState A),
        t = M.tau S A (M.exists_avoidsOrCompresses_of_hasAvoidable hav) }

/-- Extremal function `f_{gen}(n, s, a)` (Section 1.1 of `main.tex`). -/
noncomputable def fGen (n s a : ℕ) : ℕ :=
  sSup (fGenSet n s a)

/-! ## Theorem 1.3 Upper Bounds, `BddAbove`, and Monotonicity on `fGen`, `fSync`, `fSc2` -/

private theorem mem_fGenSet_le_sub {n s a t : ℕ} (ht : t ∈ fGenSet n s a) : t ≤ n - a := by
  rcases ht with ⟨m, M, S, A, _, hAc, hAne, hAS, hav, rfl⟩
  rw [Semiautomaton.tau_le_iff]
  rcases M.subspace_avoid_or_compress_bound hAne hAS hav with ⟨w, hlen, hw⟩
  rw [Fintype.card_fin, hAc] at hlen
  exact ⟨w, hlen, hw⟩

theorem fGenSet_bddAbove (n s a : ℕ) : BddAbove (fGenSet n s a) :=
  ⟨n - a, fun _ ht => mem_fGenSet_le_sub ht⟩

/-- **Theorem 1.3(i) in Literal Function Form**: `f_{gen}(n, s, a) ≤ n - a`. -/
theorem fGen_le_sub (n s a : ℕ) : fGen n s a ≤ n - a :=
  nat_sSup_le (fun _ ht => mem_fGenSet_le_sub ht)

private theorem mem_fSyncSet_le_min_frankl {n s a t : ℕ} (ht : t ∈ fSyncSet n s a) :
    t ≤ min (n - a) (Nat.choose (n - s + 2) 2) := by
  rcases ht with ⟨m, M, S, A, hSc, hAc, hsync, hAne, hAS, rfl⟩
  rw [Semiautomaton.tau_le_iff]
  rcases M.sync_avoid_or_compress_combined_bound hsync hAne hAS with ⟨w, hlen, hw⟩
  rw [Fintype.card_fin, hSc, hAc] at hlen
  exact ⟨w, hlen, hw⟩

theorem fSyncSet_bddAbove (n s a : ℕ) : BddAbove (fSyncSet n s a) :=
  ⟨min (n - a) (Nat.choose (n - s + 2) 2), fun _ ht => mem_fSyncSet_le_min_frankl ht⟩

/-- **Theorem 1.3(iii) in Literal Function Form**:
`f_{sync}(n, s, a) ≤ min (n - a) C(n - s + 2, 2)`. -/
theorem fSync_le_min_frankl (n s a : ℕ) :
    fSync n s a ≤ min (n - a) (Nat.choose (n - s + 2) 2) :=
  nat_sSup_le (fun _ ht => mem_fSyncSet_le_min_frankl ht)

theorem fSync_le_sub (n s a : ℕ) : fSync n s a ≤ n - a :=
  (fSync_le_min_frankl n s a).trans (Nat.min_le_left _ _)

private theorem fSc2Set_subset_fSyncSet (n s a : ℕ) : fSc2Set n s a ⊆ fSyncSet n s a := by
  rintro t ⟨M, S, A, _, hSc, hAc, hsync, hAne, hAS, rfl⟩
  let eB : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq Fintype.card_bool
  let M' := M.reindexAlphabet eB
  have hsync' : M'.IsSynchronizing := M.isSynchronizing_reindexAlphabet eB hsync
  refine ⟨2, M', S, A, hSc, hAc, hsync', hAne, hAS, ?_⟩
  exact (M.tau_reindexAlphabet eB S A _ _).symm

theorem fSc2Set_bddAbove (n s a : ℕ) : BddAbove (fSc2Set n s a) :=
  (fSyncSet_bddAbove n s a).mono (fSc2Set_subset_fSyncSet n s a)

/-- Fundamental monotonicity: `f_{sc,2}(n, s, a) ≤ f_{sync}(n, s, a)`. -/
theorem fSc2_le_fSync (n s a : ℕ) : fSc2 n s a ≤ fSync n s a :=
  nat_sSup_le (fun _ ht => le_csSup (fSyncSet_bddAbove n s a) (fSc2Set_subset_fSyncSet n s a ht))

private theorem fSc2Set_subset_fGenSet {n : ℕ} (hn : 2 ≤ n) (s a : ℕ) :
    fSc2Set n s a ⊆ fGenSet n s a := by
  rintro t ⟨M, S, A, hsc, hSc, hAc, hsync, hAne, hAS, rfl⟩
  have hav : M.HasAvoidableState A :=
    Semiautomaton.hasAvoidableState_of_sc_sync hsc hsync (by rw [Fintype.card_fin]; exact hn) hAne
  let eB : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq Fintype.card_bool
  let M' := M.reindexAlphabet eB
  have hav' : M'.HasAvoidableState A := M.hasAvoidableState_reindexAlphabet eB hav
  refine ⟨2, M', S, A, hSc, hAc, hAne, hAS, hav', ?_⟩
  exact (M.tau_reindexAlphabet eB S A _ _).symm

/-- Fundamental monotonicity (`n ≥ 2`): `f_{sc,2}(n, s, a) ≤ f_{gen}(n, s, a)` (via Prop. 2.2). -/
theorem fSc2_le_fGen {n : ℕ} (hn : 2 ≤ n) (s a : ℕ) : fSc2 n s a ≤ fGen n s a :=
  nat_sSup_le (fun _ ht => le_csSup (fGenSet_bddAbove n s a) (fSc2Set_subset_fGenSet hn s a ht))

/-! ## Universe-Polymorphic Universality Over Arbitrary State Types and Alphabets -/

/-- **Universe-Polymorphic Universality of `fGen`**:
For ANY finite state type `Q : Type u` (`Fintype.card Q = n`) and ANY (even infinite!) alphabet
`Sigma : Type v`, every `M : Semiautomaton Q Sigma` and `∅ ≠ A ⊂ S ⊆ Q` (`|S| = s, |A| = a`)
with `M.HasAvoidableState A` satisfies `τ_M(S, A) ≤ f_{gen}(n, s, a)`. -/
theorem tau_le_fGen {Q : Type*} {Sigma : Type*} [Fintype Q] [DecidableEq Q]
    {n s a : ℕ} (hn : Fintype.card Q = n)
    (M : Semiautomaton Q Sigma) {S A : Finset Q}
    (hSc : S.card = s) (hAc : A.card = a) (hAne : A.Nonempty) (hAS : A ⊂ S)
    (hav : M.HasAvoidableState A)
    (hex : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) :
    M.tau S A hex ≤ fGen n s a := by
  let eQ : Q ≃ Fin n := Fintype.equivFinOfCardEq hn
  let M₁ := M.reindexStates eQ
  let S₁ := S.map eQ.toEmbedding
  let A₁ := A.map eQ.toEmbedding
  have hav₁ : M₁.HasAvoidableState A₁ := M.hasAvoidableState_reindexStates eQ hav
  have htau₁ : M.tau S A hex = M₁.tau S₁ A₁ (M₁.exists_avoidsOrCompresses_of_hasAvoidable hav₁) :=
    (M.tau_reindexStates eQ S A hex _).symm
  rcases M₁.exists_fin_alphabet_iso with ⟨m, M₂, hfwd, hbwd⟩
  have hav₂ : M₂.HasAvoidableState A₁ := by
    rcases hav₁ with ⟨q₀, hq₀A, w₀, hw₀⟩
    rcases hfwd Finset.univ w₀ with ⟨w₀', _, hEq⟩
    exact ⟨q₀, hq₀A, w₀', by rw [hEq]; exact hw₀⟩
  have htau₂ : M₁.tau S₁ A₁ (M₁.exists_avoidsOrCompresses_of_hasAvoidable hav₁) =
      M₂.tau S₁ A₁ (M₂.exists_avoidsOrCompresses_of_hasAvoidable hav₂) := by
    apply le_antisymm
    · rw [Semiautomaton.tau_le_iff]
      rcases M₂.tau_spec S₁ A₁ (M₂.exists_avoidsOrCompresses_of_hasAvoidable hav₂)
        with ⟨w', hlen', hw'⟩
      rcases hbwd S₁ w' with ⟨w, hlen, hEq⟩
      refine ⟨w, by omega, ?_⟩
      simpa [Semiautomaton.AvoidsOrCompresses, hEq] using hw'
    · rw [Semiautomaton.tau_le_iff]
      rcases M₁.tau_spec S₁ A₁ (M₁.exists_avoidsOrCompresses_of_hasAvoidable hav₁)
        with ⟨w, hlen, hw⟩
      rcases hfwd S₁ w with ⟨w', hlen', hEq⟩
      refine ⟨w', by omega, ?_⟩
      simpa [Semiautomaton.AvoidsOrCompresses, hEq] using hw
  rw [htau₁, htau₂]
  apply le_csSup (fGenSet_bddAbove n s a)
  refine ⟨m, M₂, S₁, A₁, ?_, ?_, ?_, ?_, hav₂, rfl⟩
  · simpa [S₁] using hSc
  · simpa [A₁] using hAc
  · simpa [A₁] using hAne
  · simpa [S₁, A₁, Finset.map_ssubset_map] using hAS

/-- **Universe-Polymorphic Universality of `fSync`**:
For ANY finite state type `Q : Type u` (`Fintype.card Q = n`) and ANY (even infinite!) alphabet
`Sigma : Type v`, every synchronizing `M : Semiautomaton Q Sigma` and `∅ ≠ A ⊂ S ⊆ Q`
(`|S| = s, |A| = a`) satisfies `τ_M(S, A) ≤ f_{sync}(n, s, a)`. -/
theorem tau_le_fSync {Q : Type*} {Sigma : Type*} [Fintype Q] [DecidableEq Q]
    {n s a : ℕ} (hn : Fintype.card Q = n)
    (M : Semiautomaton Q Sigma) (hsync : M.IsSynchronizing) {S A : Finset Q}
    (hSc : S.card = s) (hAc : A.card = a) (hAne : A.Nonempty) (hAS : A ⊂ S)
    (hex : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) :
    M.tau S A hex ≤ fSync n s a := by
  let eQ : Q ≃ Fin n := Fintype.equivFinOfCardEq hn
  let M₁ := M.reindexStates eQ
  let S₁ := S.map eQ.toEmbedding
  let A₁ := A.map eQ.toEmbedding
  have hsync₁ : M₁.IsSynchronizing := M.isSynchronizing_reindexStates eQ hsync
  have hAne₁ : A₁.Nonempty := by simpa [A₁] using hAne
  have hAS₁ : A₁ ⊂ S₁ := by simpa [S₁, A₁, Finset.map_ssubset_map] using hAS
  have htau₁ : M.tau S A hex =
      M₁.tau S₁ A₁ (M₁.exists_avoidsOrCompresses_of_sync hsync₁ hAne₁ hAS₁) :=
    (M.tau_reindexStates eQ S A hex _).symm
  rcases M₁.exists_fin_alphabet_iso with ⟨m, M₂, hfwd, hbwd⟩
  have hsync₂ : M₂.IsSynchronizing := by
    rcases hsync₁ with ⟨w₀, hw₀⟩
    rcases hfwd Finset.univ w₀ with ⟨w₀', _, hEq⟩
    exact ⟨w₀', by rw [hEq]; exact hw₀⟩
  have htau₂ : M₁.tau S₁ A₁ (M₁.exists_avoidsOrCompresses_of_sync hsync₁ hAne₁ hAS₁) =
      M₂.tau S₁ A₁ (M₂.exists_avoidsOrCompresses_of_sync hsync₂ hAne₁ hAS₁) := by
    apply le_antisymm
    · rw [Semiautomaton.tau_le_iff]
      rcases M₂.tau_spec S₁ A₁ (M₂.exists_avoidsOrCompresses_of_sync hsync₂ hAne₁ hAS₁)
        with ⟨w', hlen', hw'⟩
      rcases hbwd S₁ w' with ⟨w, hlen, hEq⟩
      refine ⟨w, by omega, ?_⟩
      simpa [Semiautomaton.AvoidsOrCompresses, hEq] using hw'
    · rw [Semiautomaton.tau_le_iff]
      rcases M₁.tau_spec S₁ A₁ (M₁.exists_avoidsOrCompresses_of_sync hsync₁ hAne₁ hAS₁)
        with ⟨w, hlen, hw⟩
      rcases hfwd S₁ w with ⟨w', hlen', hEq⟩
      refine ⟨w', by omega, ?_⟩
      simpa [Semiautomaton.AvoidsOrCompresses, hEq] using hw
  rw [htau₁, htau₂]
  apply le_csSup (fSyncSet_bddAbove n s a)
  exact ⟨m, M₂, S₁, A₁, by simpa [S₁] using hSc, by simpa [A₁] using hAc, hsync₂, hAne₁, hAS₁, rfl⟩

/-- **Universe-Polymorphic Universality of `fSc2`**:
For ANY finite state type `Q : Type u` (`Fintype.card Q = n`) and ANY binary alphabet
`Sigma : Type v` (`Fintype.card Sigma = 2`), every strongly connected synchronizing
`M : Semiautomaton Q Sigma` and `∅ ≠ A ⊂ S ⊆ Q` (`|S| = s, |A| = a`) satisfies
`τ_M(S, A) ≤ f_{sc,2}(n, s, a)`. -/
theorem tau_le_fSc2 {Q : Type*} {Sigma : Type*} [Fintype Q] [DecidableEq Q] [Fintype Sigma]
    {n s a : ℕ} (hn : Fintype.card Q = n) (hSigma : Fintype.card Sigma = 2)
    (M : Semiautomaton Q Sigma) (hsc : M.IsStronglyConnected) (hsync : M.IsSynchronizing)
    {S A : Finset Q} (hSc : S.card = s) (hAc : A.card = a) (hAne : A.Nonempty) (hAS : A ⊂ S)
    (hex : ∃ w : List Sigma, M.AvoidsOrCompresses S A w) :
    M.tau S A hex ≤ fSc2 n s a := by
  let eQ : Q ≃ Fin n := Fintype.equivFinOfCardEq hn
  let eS : Sigma ≃ Bool := Fintype.equivOfCardEq (by rw [hSigma, Fintype.card_bool])
  let M₁ := M.reindexStates eQ
  let S₁ := S.map eQ.toEmbedding
  let A₁ := A.map eQ.toEmbedding
  have hsc₁ : M₁.IsStronglyConnected := M.isStronglyConnected_reindexStates eQ hsc
  have hsync₁ : M₁.IsSynchronizing := M.isSynchronizing_reindexStates eQ hsync
  have hAne₁ : A₁.Nonempty := by simpa [A₁] using hAne
  have hAS₁ : A₁ ⊂ S₁ := by simpa [S₁, A₁, Finset.map_ssubset_map] using hAS
  let M₂ := M₁.reindexAlphabet eS
  have hsc₂ : M₂.IsStronglyConnected := M₁.isStronglyConnected_reindexAlphabet eS hsc₁
  have hsync₂ : M₂.IsSynchronizing := M₁.isSynchronizing_reindexAlphabet eS hsync₁
  have htau : M.tau S A hex =
      M₂.tau S₁ A₁ (M₂.exists_avoidsOrCompresses_of_sync hsync₂ hAne₁ hAS₁) := by
    rw [← M.tau_reindexStates eQ S A hex (M₁.exists_avoidsOrCompresses_of_sync hsync₁ hAne₁ hAS₁)]
    exact (M₁.tau_reindexAlphabet eS S₁ A₁ _ _).symm
  rw [htau]
  apply le_csSup (fSc2Set_bddAbove n s a)
  exact ⟨M₂, S₁, A₁, hsc₂, by simpa [S₁] using hSc, by simpa [A₁] using hAc,
    hsync₂, hAne₁, hAS₁, rfl⟩

/-! ## Master Bridge Theorems and Literal Function Statements of Theorems 1.5–1.9 -/

/-- Bridge from `IsTightAvoidCompressThreshold n s a B` to `fSc2 n s a = B ∧ fSync n s a = B`. -/
theorem fSc2_and_fSync_eq_of_tight {n s a B : ℕ}
    (ht : IsTightAvoidCompressThreshold n s a B) :
    fSc2 n s a = B ∧ fSync n s a = B := by
  rcases ht with ⟨hup_sync, ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno, hex⟩⟩
  have h_ex := M.exists_avoidsOrCompresses_of_sync hsy hAne hAS
  have htau_ge : B ≤ M.tau S A h_ex := (M.le_tau_iff S A h_ex B).mpr hno
  have htau_le : M.tau S A h_ex ≤ B := by
    rw [M.tau_le_iff S A h_ex B]
    rcases hex with ⟨w, hlen, hw⟩
    exact ⟨w, hlen.le, hw⟩
  have htau_eq : M.tau S A h_ex = B := le_antisymm htau_le htau_ge
  have hB_le_fSc2 : B ≤ fSc2 n s a := by
    rw [← htau_eq]
    apply le_csSup (fSc2Set_bddAbove n s a)
    exact ⟨M, S, A, hsc, hSc, hAc, hsy, hAne, hAS, rfl⟩
  have hfSync_le_B : fSync n s a ≤ B := by
    apply nat_sSup_le
    rintro t ⟨m, M', S', A', hSc', hAc', hsy', hAne', hAS', rfl⟩
    rw [Semiautomaton.tau_le_iff]
    exact hup_sync (Fin m) M' hsy' S' A' hSc' hAc' hAne' hAS'
  have hmono := fSc2_le_fSync n s a
  omega

/-- Bridge from `IsTightUniversalAvoidCompressThreshold n s a B` (`n ≥ 2`) to
`fSc2 n s a = B ∧ fSync n s a = B ∧ fGen n s a = B`. -/
theorem fSc2_fSync_fGen_eq_of_universal {n s a B : ℕ} (hn : 2 ≤ n)
    (hu : IsTightUniversalAvoidCompressThreshold n s a B) :
    fSc2 n s a = B ∧ fSync n s a = B ∧ fGen n s a = B := by
  rcases hu with ⟨hup_gen, ht⟩
  rcases fSc2_and_fSync_eq_of_tight ht with ⟨h1, h2⟩
  have hB_le_fGen : B ≤ fGen n s a := by
    have hm := fSc2_le_fGen hn s a
    omega
  have hfGen_le_B : fGen n s a ≤ B := by
    apply nat_sSup_le
    rintro t ⟨m, M', S', A', hSc', hAc', hAne', hAS', hav', rfl⟩
    rw [Semiautomaton.tau_le_iff]
    exact hup_gen (Fin m) M' S' A' hSc' hAc' hAne' hAS' hav'
  exact ⟨h1, h2, le_antisymm hfGen_le_B hB_le_fGen⟩

/-- **Corollary 4.4 in Literal Function Form**: `f_{gen}(n, n - 2, a) ≤ min (n - a) 6`. -/
theorem fGen_corank_two_le {n a : ℕ} (hn : 4 ≤ n) :
    fGen n (n - 2) a ≤ min (n - a) 6 := by
  apply nat_sSup_le
  rintro t ⟨m, M, S, A, hSc, hAc, hAne, hAS, hav, rfl⟩
  rw [Semiautomaton.tau_le_iff]
  rcases M.corank_two_general_upper (by rw [Fintype.card_fin]; exact hn) hAne hAS
    (by rw [Fintype.card_fin]; exact hSc) hav with ⟨w, hlen, hw⟩
  rw [Fintype.card_fin, hAc] at hlen
  exact ⟨w, hlen, hw⟩

/-- **Theorem 1.5(i) in Literal Function Form (Corank 0 Without Synchronizability)**:
For all `n ≥ 2` and `1 ≤ a < n`, `fSc2 n n a = 1 ∧ fSync n n a = 1 ∧ fGen n n a = 1`. -/
theorem corank_zero_f_eq {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    fSc2 n n a = 1 ∧ fSync n n a = 1 ∧ fGen n n a = 1 :=
  fSc2_fSync_fGen_eq_of_universal hn (theorem2_corank_zero_universal_exact hn ha1 han)

/-- **Theorem 1.5(ii) in Literal Function Form (Corank 1 Without Synchronizability)**:
For all `n ≥ 3` and `1 ≤ a ≤ n - 2`,
`fSc2 n (n - 1) a = min (n - a) 3 ∧ fSync n (n - 1) a = min (n - a) 3 ∧
 fGen n (n - 1) a = min (n - a) 3`. -/
theorem corank_one_f_eq {n a : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 2) :
    fSc2 n (n - 1) a = min (n - a) 3 ∧
    fSync n (n - 1) a = min (n - a) 3 ∧
    fGen n (n - 1) a = min (n - a) 3 :=
  fSc2_fSync_fGen_eq_of_universal (by omega) (theorem2_corank_one_universal_exact hn ha1 ha_ub)

/-- **Theorem 1.6 in Literal Function Form (Corank 2 Without Synchronizability)**:
For all `n ≥ 4` and `1 ≤ a ≤ n - 3`,
`fSc2 n (n - 2) a = min (n - a) 6 ∧ fSync n (n - 2) a = min (n - a) 6 ∧
 fGen n (n - 2) a = min (n - a) 6`. -/
theorem corank_two_f_eq {n a : ℕ} (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 3) :
    fSc2 n (n - 2) a = min (n - a) 6 ∧
    fSync n (n - 2) a = min (n - a) 6 ∧
    fGen n (n - 2) a = min (n - a) 6 :=
  fSc2_fSync_fGen_eq_of_universal (by omega) (theorem3_corank_two_universal_exact hn ha1 ha_ub)

/-- **Theorem 1.7(i) in Literal Function Form (Gap `s - a = 1`)**: -/
theorem gap_one_f_eq {n a : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 2) :
    fSc2 n (a + 1) a = n - a ∧ fSync n (a + 1) a = n - a ∧ fGen n (a + 1) a = n - a :=
  fSc2_fSync_fGen_eq_of_universal (by omega)
    (universal_of_tight_subspace (theorem4_gap_one_exact hn ha1 ha_ub))

/-- **Theorem 1.7(ii) in Literal Function Form (Gap `s - a = 2`)**: -/
theorem gap_two_f_eq {n a : ℕ} (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 3) :
    fSc2 n (a + 2) a = n - a ∧ fSync n (a + 2) a = n - a ∧ fGen n (a + 2) a = n - a :=
  fSc2_fSync_fGen_eq_of_universal (by omega)
    (universal_of_tight_subspace (theorem4_gap_two_exact hn ha1 ha_ub))

/-- **Theorem 1.7(iii) in Literal Function Form (Gap `s - a = 3`)**: -/
theorem gap_three_f_eq {n a : ℕ} (hn : 6 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 5) :
    fSc2 n (a + 3) a = n - a ∧ fSync n (a + 3) a = n - a ∧ fGen n (a + 3) a = n - a :=
  fSc2_fSync_fGen_eq_of_universal (by omega)
    (universal_of_tight_subspace (theorem4_gap_three_exact hn ha1 ha_ub))

/-- **Theorem 1.8(i) in Literal Function Form (Corank 3, `4 ≤ n - a ≤ 9`)**: -/
theorem corank_three_f_eq_le_nine {n a : ℕ}
    (hn : 5 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 4) (hna9 : n - a ≤ 9) :
    fSc2 n (n - 3) a = n - a ∧ fSync n (n - 3) a = n - a ∧ fGen n (n - 3) a = n - a :=
  fSc2_fSync_fGen_eq_of_universal (by omega)
    (theorem_corank_three_exact_le_nine hn ha1 ha_ub hna9)

/-- **Theorem 1.8(ii) in Literal Function Form (Corank 3 Sandwich, `n - a ≥ 10`)**:
For all `n ≥ 11` and `1 ≤ a ≤ n - 10`,
`9 ≤ fSc2 n (n - 3) a ∧ fSc2 n (n - 3) a ≤ fSync n (n - 3) a ∧ fSync n (n - 3) a ≤ 10`. -/
theorem corank_three_f_sandwich_ge_ten {n a : ℕ}
    (hn : 11 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 10) :
    9 ≤ fSc2 n (n - 3) a ∧ fSc2 n (n - 3) a ≤ fSync n (n - 3) a ∧ fSync n (n - 3) a ≤ 10 := by
  refine ⟨?_, fSc2_le_fSync n (n - 3) a, ?_⟩
  · rcases w10Spliced_corank_three_lower (n := n) (a := a) (by omega) ha1 (by omega)
      with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
    have h_ex := M.exists_avoidsOrCompresses_of_sync hsy hAne hAS
    have h9 : 9 ≤ M.tau S A h_ex := (M.le_tau_iff S A h_ex 9).mpr hno
    refine h9.trans (le_csSup (fSc2Set_bddAbove n (n - 3) a) ?_)
    exact ⟨M, S, A, hsc, hSc, hAc, hsy, hAne, hAS, rfl⟩
  · have hup := fSync_le_min_frankl n (n - 3) a
    have hk : n - (n - 3) + 2 = 5 := by omega
    rw [hk, show Nat.choose 5 2 = 10 by decide] at hup
    exact hup.trans (Nat.min_le_right _ _)

/-- **Complete Classification for `2 ≤ n ≤ 8` (All 84 Triples) in Literal Function Form**: -/
theorem complete_classification_f_eq_le_eight {n s a : ℕ}
    (hn2 : 2 ≤ n) (hn8 : n ≤ 8) (ha1 : 1 ≤ a) (has : a < s) (hsn : s ≤ n) :
    fSc2 n s a = min (n - a) (Nat.choose (n - s + 2) 2) ∧
    fSync n s a = min (n - a) (Nat.choose (n - s + 2) 2) :=
  fSc2_and_fSync_eq_of_tight (theorem5_complete_classification_le_eight hn2 hn8 ha1 has hsn)

/-- **Theorem 1.9 in Literal Function Form (Complete Classification for `2 ≤ n ≤ 9`, All 120 Triples)**: -/
theorem complete_classification_f_eq_le_nine {n s a : ℕ}
    (hn2 : 2 ≤ n) (hn9 : n ≤ 9) (ha1 : 1 ≤ a) (has : a < s) (hsn : s ≤ n) :
    fSc2 n s a = min (n - a) (Nat.choose (n - s + 2) 2) ∧
    fSync n s a = min (n - a) (Nat.choose (n - s + 2) 2) :=
  fSc2_and_fSync_eq_of_tight (theorem5_complete_classification_le_nine hn2 hn9 ha1 has hsn)

end AvoidCompress

end
