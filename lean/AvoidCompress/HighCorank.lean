module

public import AvoidCompress.FranklBound

@[expose] public section

/-!
# Exact Avoid-or-Compress Thresholds at Corank 0 and Corank 1 (Theorem 2)

We establish the sharp upper bounds for Corank 0 (`|S| = n`) and Corank 1 (`|S| = n - 1`)
across BOTH general non-synchronizing semiautomata (assuming only `HasAvoidableState M A`)
AND synchronizing semiautomata:
- **Corank 0 (`|S| = n`)**: `≤ 1` (strictly improving Lemma 3's `n - |A|` for all `|A| ≤ n - 2`).
- **Corank 1 (`|S| = n - 1`)**: `≤ min (n - |A|) 3` even without synchronizability or strong
  connectivity (strictly improving Lemma 3's `n - |A|` for all `n - |A| ≥ 4`).
-/

namespace AvoidCompress

namespace Semiautomaton

section HighCorank

variable {Q Sigma : Type*} [Fintype Q] [DecidableEq Q]

/-- If `M.HasAvoidableState A`, there exists at least one non-injective letter `c* : Sigma`. -/
private theorem exists_noninjective_letter_of_hasAvoidable (M : Semiautomaton Q Sigma)
    {A : Finset Q} (hav : M.HasAvoidableState A) :
    ∃ c : Sigma, (M.evalSet Finset.univ [c]).card < Fintype.card Q := by
  by_contra hall
  push Not at hall
  have hstep_univ : ∀ c : Sigma, M.evalSet Finset.univ [c] = Finset.univ := by
    intro c
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ]
    exact hall c
  have hword_univ : ∀ w : List Sigma, M.evalSet Finset.univ w = Finset.univ := by
    intro w
    induction w with
    | nil => simp
    | cons c w ih =>
        rw [evalSet_cons, ← evalSet_singleton, hstep_univ c, ih]
  rcases hav with ⟨q₀, _, w₀, hw₀⟩
  rw [hword_univ w₀] at hw₀
  exact hw₀ (Finset.mem_univ q₀)

/-- **Theorem 2(i) Upper Bound (Corank 0, General Automata)**:
If `|S| = n` (`S = Finset.univ`) and `M.HasAvoidableState A`, there exists a 1-letter word
compressing `S` (hence avoiding-or-compressing `(S, A)` in length `≤ 1`). -/
theorem corank_zero_general_upper (M : Semiautomaton Q Sigma)
    {S A : Finset Q} (hS : S.card = Fintype.card Q) (hav : M.HasAvoidableState A) :
    ∃ w : List Sigma, w.length ≤ 1 ∧ M.AvoidsOrCompresses S A w := by
  have hSuniv : S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by rw [Finset.card_univ, hS])
  rcases exists_noninjective_letter_of_hasAvoidable M hav with ⟨c, hc⟩
  refine ⟨[c], by simp, Or.inr ?_⟩
  rw [hSuniv]
  simpa [hS] using hc

/-- **Theorem 2(i) Upper Bound (Corank 0, Synchronizing Automata)**:
In any synchronizing `n`-state automaton (`n ≥ 2`), when `|S| = n`, there exists an
avoid-or-compress word of length `≤ 1`. -/
theorem corank_zero_sync_upper (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) (hn : 2 ≤ Fintype.card Q)
    {S A : Finset Q} (hS : S.card = Fintype.card Q) :
    ∃ w : List Sigma, w.length ≤ 1 ∧ M.AvoidsOrCompresses S A w := by
  have hS2 : 2 ≤ S.card := by omega
  rcases M.subset_compress_frankl_bound (hsync.isCompressible hS2) with ⟨w, hlen, hcomp⟩
  rw [hS, Nat.sub_self] at hlen
  have h1 : Nat.choose 2 2 = 1 := by decide
  rw [h1] at hlen
  exact ⟨w, hlen, Or.inr hcomp⟩

/-- Unique colliding pair lemma for maps reducing `Finset.univ` by 1. -/
private theorem colliding_pair_of_card_image_pred {f : Q → Q}
    (hf : (Finset.univ.image f).card < Fintype.card Q) :
    ∃ u v : Q, u ≠ v ∧ f u = f v ∧
      ∀ x : Q, ((Finset.univ.erase x).image f).card = Fintype.card Q - 1 →
        x = u ∨ x = v := by
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Finset.card_image_of_injective Finset.univ hinj
    rw [Finset.card_univ] at hcard
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨u, v, huv_eq, huv_ne⟩
  refine ⟨u, v, huv_ne, huv_eq, ?_⟩
  intro x hx_card
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hxu, hxv⟩
  have hu_mem : u ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxu.symm, Finset.mem_univ u⟩
  have hv_mem : v ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxv.symm, Finset.mem_univ v⟩
  have hsub : (Finset.univ.erase x).image f ⊆ ((Finset.univ.erase x).erase v).image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    rw [Finset.mem_image]
    by_cases hqv : q = v
    · subst hqv
      exact ⟨u, Finset.mem_erase.mpr ⟨huv_ne, hu_mem⟩, huv_eq⟩
    · exact ⟨q, Finset.mem_erase.mpr ⟨hqv, hq⟩, rfl⟩
  have hlt : ((Finset.univ.erase x).image f).card < (Finset.univ.erase x).card := by
    calc
      ((Finset.univ.erase x).image f).card
          ≤ (((Finset.univ.erase x).erase v).image f).card := Finset.card_le_card hsub
      _ ≤ ((Finset.univ.erase x).erase v).card := Finset.card_image_le
      _ < (Finset.univ.erase x).card := Finset.card_erase_lt_of_mem hv_mem
  have herase : (Finset.univ.erase x).card = Fintype.card Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  omega

/-- Every subset of `Q` of cardinality `|Q| - 1` has the form `Finset.univ.erase x`. -/
private theorem eq_univ_erase_of_card_pred {T : Finset Q}
    (hT : T.card = Fintype.card Q - 1) (hn : 1 ≤ Fintype.card Q) :
    ∃ x : Q, T = Finset.univ.erase x := by
  have hdiff : (Finset.univ \ T).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT]
    omega
  rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  ext q
  have hqx : q ∈ Finset.univ \ T ↔ q = x := by
    rw [hx, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hqx
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

omit [Fintype Q] in
/-- Subset family invariance lemma under letter transitions. -/
private theorem evalSet_mem_of_closed (M : Semiautomaton Q Sigma)
    (F : Set (Finset Q))
    (hclosed : ∀ T ∈ F, ∀ c : Sigma, M.evalSet T [c] ∈ F) :
    ∀ (w : List Sigma) {T : Finset Q}, T ∈ F → M.evalSet T w ∈ F
  | [], _, hT => by simpa using hT
  | c :: w, T, hT => by
      rw [evalSet_cons, ← evalSet_singleton]
      exact evalSet_mem_of_closed M F hclosed w (hclosed T hT c)

/-- **Theorem 2(ii) Upper Bound (Corank 1, General Non-Synchronizing Automata)**:
In ANY `n`-state semiautomaton (`n ≥ 3`), for any nonempty `A ⊂ S ⊆ Q` with `|S| = n - 1` and
`M.HasAvoidableState A`, there exists a word `w` of length at most `min (n - |A|) 3` that
either avoids `A` from `S` or compresses `S`. -/
theorem corank_one_general_upper (M : Semiautomaton Q Sigma)
    (hn : 3 ≤ Fintype.card Q)
    {S A : Finset Q} (hAne : A.Nonempty) (hAS : A ⊂ S)
    (hS : S.card = Fintype.card Q - 1) (hav : M.HasAvoidableState A) :
    ∃ w : List Sigma, w.length ≤ min (Fintype.card Q - A.card) 3 ∧ M.AvoidsOrCompresses S A w := by
  by_cases hle : Fintype.card Q - A.card ≤ 3
  · rw [min_eq_left hle]
    exact M.subspace_avoid_or_compress_bound hAne hAS hav
  · rw [min_eq_right (le_of_not_ge hle)]
    by_contra hcontra
    push Not at hcontra
    have hkeep : ∀ w : List Sigma, w.length ≤ 3 →
        A ⊆ M.evalSet S w ∧ (M.evalSet S w).card = Fintype.card Q - 1 := by
      intro w hw
      have hnot := hcontra w hw
      unfold AvoidsOrCompresses at hnot
      push Not at hnot
      exact ⟨hnot.1, (le_antisymm (M.card_evalSet_le S w) hnot.2).trans hS⟩
    rcases eq_univ_erase_of_card_pred hS (by omega) with ⟨c₀, hc₀⟩
    rcases exists_noninjective_letter_of_hasAvoidable M hav with ⟨c_star, hc_star⟩
    rcases colliding_pair_of_card_image_pred (f := fun q => M.step q c_star)
      (by simpa [evalSet_singleton] using hc_star) with ⟨u_star, v_star, _, _, hpair_mem⟩
    have h_in_pair : ∀ (w : List Sigma) (x : Q),
        w.length ≤ 2 → M.evalSet S w = Finset.univ.erase x → (x = u_star ∨ x = v_star) := by
      intro w x hw hTw
      have hlen : (w ++ [c_star]).length ≤ 3 := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hcard3 := (hkeep (w ++ [c_star]) hlen).2
      rw [evalSet_append, hTw, evalSet_singleton] at hcard3
      exact hpair_mem x hcard3
    have hc₀_pair : c₀ = u_star ∨ c₀ = v_star :=
      h_in_pair [] c₀ (by simp) (by simpa using hc₀)
    by_cases hall_fix : ∀ c : Sigma, M.evalSet S [c] = S
    · -- Case 1: Every letter maps `S` to `S`. Then `{univ, S}` is transition-closed.
      let F : Set (Finset Q) := { T | T = Finset.univ ∨ T = S }
      have hF_closed : ∀ T ∈ F, ∀ c : Sigma, M.evalSet T [c] ∈ F := by
        intro T hT c
        rcases hT with rfl | rfl
        · by_cases hfull : (M.evalSet Finset.univ [c]).card = Fintype.card Q
          · left
            exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              (by rw [Finset.card_univ, hfull])
          · right
            have hlt : (M.evalSet Finset.univ [c]).card < Fintype.card Q :=
              lt_of_le_of_ne (by simpa using M.card_evalSet_le Finset.univ [c]) hfull
            have hsub : M.evalSet S [c] ⊆ M.evalSet Finset.univ [c] :=
              M.evalSet_mono (Finset.subset_univ S) [c]
            rw [hall_fix c] at hsub
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        · right
          exact hall_fix c
      rcases hav with ⟨q₀, hq₀A, w₀, hw₀⟩
      have hmem := evalSet_mem_of_closed M F hF_closed w₀ (Or.inl rfl)
      rcases hmem with h1 | h2
      · rw [h1] at hw₀
        exact hw₀ (Finset.mem_univ q₀)
      · rw [h2] at hw₀
        exact hw₀ (hAS.1 hq₀A)
    · -- Case 2: Some letter `c₁` moves `S` to `S₁ = univ.erase p₁ ≠ S`.
      push Not at hall_fix
      rcases hall_fix with ⟨c₁, hc₁_ne⟩
      have h1_keep := hkeep [c₁] (by simp)
      rcases eq_univ_erase_of_card_pred h1_keep.2 (by omega) with ⟨p₁, hp₁⟩
      have hp₁_ne_c₀ : p₁ ≠ c₀ := by
        intro heq
        apply hc₁_ne
        rw [hp₁, heq, hc₀]
      have hp₁_pair : p₁ = u_star ∨ p₁ = v_star :=
        h_in_pair [c₁] p₁ (by simp) hp₁
      -- Hence `{u_star, v_star} = {c₀, p₁}`!
      have hpair_eq : ∀ y : Q, (y = u_star ∨ y = v_star) → (y = c₀ ∨ y = p₁) := by
        intro y hy
        rcases hc₀_pair with rfl | rfl <;> rcases hp₁_pair with hpu | hpv
        · exfalso; exact hp₁_ne_c₀ hpu
        · rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hpv.symm
        · rcases hy with rfl | rfl
          · exact Or.inr hpu.symm
          · exact Or.inl rfl
        · exfalso; exact hp₁_ne_c₀ hpv
      let S₁ := Finset.univ.erase p₁
      let F : Set (Finset Q) := { T | T = Finset.univ ∨ T = S ∨ T = S₁ }
      have hstep_S : ∀ c : Sigma, M.evalSet S [c] = S ∨ M.evalSet S [c] = S₁ := by
        intro c
        have hck := hkeep [c] (by simp)
        rcases eq_univ_erase_of_card_pred hck.2 (by omega) with ⟨y, hy⟩
        rcases hpair_eq y (h_in_pair [c] y (by simp) hy) with rfl | rfl
        · left; rw [hy, hc₀]
        · right; exact hy
      have hstep_S₁ : ∀ c : Sigma, M.evalSet S₁ [c] = S ∨ M.evalSet S₁ [c] = S₁ := by
        intro c
        have hck := hkeep [c₁, c] (by simp)
        have hEq : M.evalSet S [c₁, c] = M.evalSet S₁ [c] := by
          have hcat : ([c₁, c] : List Sigma) = [c₁] ++ [c] := rfl
          rw [hcat, evalSet_append, hp₁]
        rw [hEq] at hck
        rcases eq_univ_erase_of_card_pred hck.2 (by omega) with ⟨y, hy⟩
        have hy_pair := h_in_pair [c₁, c] y (by simp) (hEq.trans hy)
        rcases hpair_eq y hy_pair with rfl | rfl
        · left; rw [hy, hc₀]
        · right; exact hy
      have hF_closed : ∀ T ∈ F, ∀ c : Sigma, M.evalSet T [c] ∈ F := by
        intro T hT c
        rcases hT with rfl | rfl | rfl
        · by_cases hfull : (M.evalSet Finset.univ [c]).card = Fintype.card Q
          · left
            exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              (by rw [Finset.card_univ, hfull])
          · right
            have hlt : (M.evalSet Finset.univ [c]).card < Fintype.card Q :=
              lt_of_le_of_ne (by simpa using M.card_evalSet_le Finset.univ [c]) hfull
            have hsub : M.evalSet S [c] ⊆ M.evalSet Finset.univ [c] :=
              M.evalSet_mono (Finset.subset_univ S) [c]
            have hSc_card : (M.evalSet S [c]).card = Fintype.card Q - 1 :=
              (hkeep [c] (by simp)).2
            have hEq : M.evalSet Finset.univ [c] = M.evalSet S [c] :=
              (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            rw [hEq]
            exact hstep_S c
        · exact Or.inr (hstep_S c)
        · exact Or.inr (hstep_S₁ c)
      rcases hav with ⟨q₀, hq₀A, w₀, hw₀⟩
      have hmem := evalSet_mem_of_closed M F hF_closed w₀ (Or.inl rfl)
      rcases hmem with h1 | h2 | h3
      · rw [h1] at hw₀
        exact hw₀ (Finset.mem_univ q₀)
      · rw [h2] at hw₀
        exact hw₀ (hAS.1 hq₀A)
      · rw [h3] at hw₀
        have hAS₁ : A ⊆ S₁ := by simpa [S₁, hp₁] using h1_keep.1
        exact hw₀ (hAS₁ hq₀A)

/-- **Theorem 2(ii) Upper Bound (Corank 1, Synchronizing Automata)**:
In any synchronizing `n`-state semiautomaton (`n ≥ 3`), for any nonempty `A ⊂ S ⊆ Q` with
`|S| = n - 1`, there exists an avoid-or-compress word of length at most `min (n - |A|) 3`. -/
theorem corank_one_sync_upper (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) (hn : 3 ≤ Fintype.card Q)
    {S A : Finset Q} (hAne : A.Nonempty) (hAS : A ⊂ S)
    (hS : S.card = Fintype.card Q - 1) :
    ∃ w : List Sigma, w.length ≤ min (Fintype.card Q - A.card) 3 ∧ M.AvoidsOrCompresses S A w := by
  rcases M.sync_avoid_or_compress_combined_bound hsync hAne hAS with ⟨w, hlen, hav⟩
  refine ⟨w, ?_, hav⟩
  have hk : Fintype.card Q - S.card + 2 = 3 := by omega
  rw [hk] at hlen
  have hc3 : Nat.choose 3 2 = 3 := by decide
  rw [hc3] at hlen
  exact hlen

end HighCorank

end Semiautomaton

end AvoidCompress

end
