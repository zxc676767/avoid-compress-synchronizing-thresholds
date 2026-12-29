module

public import AvoidCompress.FranklBound

@[expose] public section

/-!
# Exact Avoid-or-Compress Thresholds at Coranks 0, 1, and 2 Without Synchronizability

We establish the sharp upper bounds for Corank 0 (`|S| = n`), Corank 1 (`|S| = n - 1`),
and Corank 2 (`|S| = n - 2`) across BOTH general non-synchronizing semiautomata
(assuming only `HasAvoidableState M A`) AND synchronizing semiautomata:
- **Corank 0 (`|S| = n`)**: `≤ 1` (strictly improving Lemma 3's `n - |A|` for all `|A| ≤ n - 2`).
- **Corank 1 (`|S| = n - 1`)**: `≤ min (n - |A|) 3` even without synchronizability or strong
  connectivity (strictly improving Lemma 3's `n - |A|` for all `n - |A| ≥ 4`).
- **Corank 2 (`|S| = n - 2`)**: `≤ min (n - |A|) 6` even without synchronizability or strong
  connectivity! In particular, whenever `S` is incompressible (`¬ M.IsCompressible S`) and
  `M.HasAvoidableState A`, there exists an avoiding word of length at most `3`.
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

/-- **Lemma 4.1 (Unique Colliding-Pair Lemma)**: For any non-surjective map `f : Q → Q`, there
exist `u ≠ v` with `f u = f v` such that `|f(Q \ {x})| = |Q| - 1` forces `x ∈ {u, v}`. -/
theorem colliding_pair_of_card_image_pred {f : Q → Q}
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

/-! ## Corank-2 General Non-Synchronizing Upper Bound (`≤ min (n - |A|) 6`) -/

omit [Fintype Q] in
/-- Loop pruning on subset trajectories confined to a finite family `F : Finset (Finset Q)`. -/
private theorem exists_short_evalSet_of_mem_finset (M : Semiautomaton Q Sigma)
    (T Z : Finset Q) (F : Finset (Finset Q))
    (hmem : ∀ u : List Sigma, M.evalSet T u ∈ F)
    (hw_ex : ∃ w : List Sigma, M.evalSet T w = Z) :
    ∃ w : List Sigma, w.length ≤ F.card - 1 ∧ M.evalSet T w = Z := by
  classical
  have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨M.evalSet T [], hmem []⟩
  let P : ℕ → Prop := fun L => ∃ w : List Sigma, w.length = L ∧ M.evalSet T w = Z
  have hP : ∃ L, P L := by
    rcases hw_ex with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  let L₀ := Nat.find hP
  rcases Nat.find_spec hP with ⟨w₀, hlen₀, heval₀⟩
  refine ⟨w₀, ?_, heval₀⟩
  by_contra hgt
  have hL_ge : F.card ≤ L₀ := by omega
  let g : Fin (L₀ + 1) → { X // X ∈ F } :=
    fun idx => ⟨M.evalSet T (w₀.take idx.1), hmem (w₀.take idx.1)⟩
  have hcard_lt : Fintype.card { X // X ∈ F } < Fintype.card (Fin (L₀ + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    omega
  rcases Fintype.exists_ne_map_eq_of_card_lt g hcard_lt with ⟨i, j, hij, hgij⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · have hji : j.1 < i.1 := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hij (Fin.ext h.symm))
    exact this j i hij.symm hgij.symm hji
  let w' := w₀.take i.1 ++ w₀.drop j.1
  have heval' : M.evalSet T w' = Z := by
    rw [evalSet_append]
    have h1 : M.evalSet T (w₀.take i.1) = M.evalSet T (w₀.take j.1) :=
      Subtype.mk.inj hgij
    rw [h1, ← evalSet_append, List.take_append_drop, heval₀]
  have hlen' : w'.length < L₀ := by
    have hi_le : i.1 ≤ w₀.length := by omega
    simp [w', List.length_append, List.length_take, List.length_drop, min_eq_left hi_le]
    omega
  exact Nat.find_min hP hlen' ⟨w', rfl, heval'⟩

/-- Complement of an unordered pair `{a, b}` in `Finset.univ`. -/
private def pairErase (a b : Q) : Finset Q :=
  (Finset.univ.erase a).erase b

private theorem pairErase_comm (a b : Q) : pairErase a b = pairErase b a := by
  ext q
  simp only [pairErase, Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

private theorem notMem_pairErase_iff {a b q : Q} :
    q ∉ pairErase a b ↔ q = a ∨ q = b := by
  simp only [pairErase, Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

private theorem pairErase_eq_of_ne {x y p₁ p₂ : Q} (hp : p₁ ≠ p₂)
    (h1 : p₁ = x ∨ p₁ = y) (h2 : p₂ = x ∨ p₂ = y) :
    pairErase x y = pairErase p₁ p₂ := by
  rcases h1 with rfl | rfl <;> rcases h2 with h2x | h2y
  · exfalso; exact hp h2x.symm
  · subst h2y; rfl
  · subst h2x; exact pairErase_comm _ _
  · exfalso; exact hp h2y.symm

/-- Every subset of `Q` of cardinality `|Q| - 2` has the form `pairErase x y` (`x ≠ y`). -/
private theorem eq_pairErase_of_card_sub_two {T : Finset Q}
    (hT : T.card = Fintype.card Q - 2) (hn : 2 ≤ Fintype.card Q) :
    ∃ x y : Q, x ≠ y ∧ T = pairErase x y := by
  have hdiff : (Finset.univ \ T).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT]
    omega
  rcases Finset.card_eq_two.mp hdiff with ⟨x, y, hxy, hEq⟩
  refine ⟨x, y, hxy, ?_⟩
  ext q
  have hq : q ∈ Finset.univ \ T ↔ q = x ∨ q = y := by
    rw [hEq, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hq
  simp only [pairErase, Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

/-- **Lemma 4.2 (Four-Transversal Lemma)**: If `f : Q → Q` has image cardinality `|Q| - 2`, then at
most `4` corank-2 subsets `T ⊆ Q` (`|T| = |Q| - 2`) map injectively onto an `(n - 2)`-element
image. -/
theorem exists_four_transversals_of_card_image_sub_two {f : Q → Q}
    (hn : 2 ≤ Fintype.card Q)
    (hf : (Finset.univ.image f).card = Fintype.card Q - 2) :
    ∃ F : Finset (Finset Q), F.card ≤ 4 ∧
      ∀ T : Finset Q, T.card = Fintype.card Q - 2 →
        (T.image f).card = Fintype.card Q - 2 → T ∈ F := by
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hc := Finset.card_image_of_injective Finset.univ hinj
    rw [Finset.card_univ] at hc
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨u₁, v₁, hfu₁v₁, hu₁v₁⟩
  let Q₁ : Finset Q := Finset.univ.erase v₁
  have hQ₁_im : Q₁.image f = Finset.univ.image f := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _))
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
    rw [Finset.mem_image]
    by_cases hqv₁ : q = v₁
    · subst hqv₁
      exact ⟨u₁, Finset.mem_erase.mpr ⟨hu₁v₁, Finset.mem_univ u₁⟩, hfu₁v₁⟩
    · exact ⟨q, Finset.mem_erase.mpr ⟨hqv₁, Finset.mem_univ q⟩, rfl⟩
  have hQ₁_card : Q₁.card = Fintype.card Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ]
  have hex₂ : ∃ u₂ ∈ Q₁, ∃ v₂ ∈ Q₁, u₂ ≠ v₂ ∧ f u₂ = f v₂ := by
    by_contra hall
    push Not at hall
    have hinj₁ : Set.InjOn f ↑Q₁ := by
      intro a ha b hb hfab
      by_contra hab
      exact hall a ha b hb hab hfab
    have hc₁ := Finset.card_image_of_injOn hinj₁
    rw [hQ₁_im, hf, hQ₁_card] at hc₁
    omega
  rcases hex₂ with ⟨u₂, hu₂Q₁, v₂, hv₂Q₁, hu₂v₂, hfu₂v₂⟩
  have hu₂v₁ : u₂ ≠ v₁ := (Finset.mem_erase.mp hu₂Q₁).1
  have hv₂v₁ : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂Q₁).1
  have hno_both : ∀ {T : Finset Q} {a b : Q},
      (T.image f).card = T.card → a ≠ b → f a = f b → ¬(a ∈ T ∧ b ∈ T) := by
    rintro T a b hTc hab hfab ⟨ha, hb⟩
    have hsub : T.image f ⊆ (T.erase b).image f := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      rw [Finset.mem_image]
      by_cases hqb : q = b
      · subst hqb
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, hfab⟩
      · exact ⟨q, Finset.mem_erase.mpr ⟨hqb, hq⟩, rfl⟩
    have hlt : (T.image f).card < T.card :=
      calc
        (T.image f).card ≤ ((T.erase b).image f).card := Finset.card_le_card hsub
        _ ≤ (T.erase b).card := Finset.card_image_le
        _ < T.card := Finset.card_erase_lt_of_mem hb
    omega
  by_cases hu₁u₂ : u₁ = u₂
  · subst hu₁u₂
    let F : Finset (Finset Q) := {pairErase u₁ v₁, pairErase u₁ v₂, pairErase v₁ v₂}
    have hFcard : F.card ≤ 4 := by
      have h1 := Finset.card_insert_le (pairErase u₁ v₁) {pairErase u₁ v₂, pairErase v₁ v₂}
      have h2 := Finset.card_insert_le (pairErase u₁ v₂) {pairErase v₁ v₂}
      rw [Finset.card_singleton] at h2
      dsimp [F]; omega
    refine ⟨F, hFcard, ?_⟩
    intro T hT hTim
    have hTc : (T.image f).card = T.card := hTim.trans hT.symm
    rcases eq_pairErase_of_card_sub_two hT hn with ⟨x, y, _, rfl⟩
    have hnb1 := hno_both hTc hu₁v₁ hfu₁v₁
    have hnb2 := hno_both hTc hu₂v₂ hfu₂v₂
    have hnb3 := hno_both hTc hv₂v₁.symm (hfu₁v₁.symm.trans hfu₂v₂)
    dsimp [F]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hu₁_in : u₁ ∈ pairErase x y
    · have hv₁_out : v₁ = x ∨ v₁ = y :=
        notMem_pairErase_iff.mp (fun hv₁_in => hnb1 ⟨hu₁_in, hv₁_in⟩)
      have hv₂_out : v₂ = x ∨ v₂ = y :=
        notMem_pairErase_iff.mp (fun hv₂_in => hnb2 ⟨hu₁_in, hv₂_in⟩)
      exact Or.inr (Or.inr (pairErase_eq_of_ne hv₂v₁.symm hv₁_out hv₂_out))
    · have hu₁_out : u₁ = x ∨ u₁ = y := notMem_pairErase_iff.mp hu₁_in
      by_cases hv₁_in : v₁ ∈ pairErase x y
      · have hv₂_out : v₂ = x ∨ v₂ = y :=
          notMem_pairErase_iff.mp (fun hv₂_in => hnb3 ⟨hv₁_in, hv₂_in⟩)
        exact Or.inr (Or.inl (pairErase_eq_of_ne hu₂v₂ hu₁_out hv₂_out))
      · have hv₁_out : v₁ = x ∨ v₁ = y := notMem_pairErase_iff.mp hv₁_in
        exact Or.inl (pairErase_eq_of_ne hu₁v₁ hu₁_out hv₁_out)
  · by_cases hu₁v₂ : u₁ = v₂
    · subst hu₁v₂
      let F : Finset (Finset Q) := {pairErase u₁ v₁, pairErase u₁ u₂, pairErase v₁ u₂}
      have hFcard : F.card ≤ 4 := by
        have h1 := Finset.card_insert_le (pairErase u₁ v₁) {pairErase u₁ u₂, pairErase v₁ u₂}
        have h2 := Finset.card_insert_le (pairErase u₁ u₂) {pairErase v₁ u₂}
        rw [Finset.card_singleton] at h2
        dsimp [F]; omega
      refine ⟨F, hFcard, ?_⟩
      intro T hT hTim
      have hTc : (T.image f).card = T.card := hTim.trans hT.symm
      rcases eq_pairErase_of_card_sub_two hT hn with ⟨x, y, _, rfl⟩
      have hnb1 := hno_both hTc hu₁v₁ hfu₁v₁
      have hnb2 := hno_both hTc hu₂v₂.symm hfu₂v₂.symm
      have hnb3 := hno_both hTc hu₂v₁.symm (hfu₁v₁.symm.trans hfu₂v₂.symm)
      dsimp [F]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hu₁_in : u₁ ∈ pairErase x y
      · have hv₁_out : v₁ = x ∨ v₁ = y :=
          notMem_pairErase_iff.mp (fun hv₁_in => hnb1 ⟨hu₁_in, hv₁_in⟩)
        have hu₂_out : u₂ = x ∨ u₂ = y :=
          notMem_pairErase_iff.mp (fun hu₂_in => hnb2 ⟨hu₁_in, hu₂_in⟩)
        exact Or.inr (Or.inr (pairErase_eq_of_ne hu₂v₁.symm hv₁_out hu₂_out))
      · have hu₁_out : u₁ = x ∨ u₁ = y := notMem_pairErase_iff.mp hu₁_in
        by_cases hv₁_in : v₁ ∈ pairErase x y
        · have hu₂_out : u₂ = x ∨ u₂ = y :=
            notMem_pairErase_iff.mp (fun hu₂_in => hnb3 ⟨hv₁_in, hu₂_in⟩)
          exact Or.inr (Or.inl (pairErase_eq_of_ne hu₂v₂.symm hu₁_out hu₂_out))
        · have hv₁_out : v₁ = x ∨ v₁ = y := notMem_pairErase_iff.mp hv₁_in
          exact Or.inl (pairErase_eq_of_ne hu₁v₁ hu₁_out hv₁_out)
    · let F : Finset (Finset Q) :=
        {pairErase u₁ u₂, pairErase u₁ v₂, pairErase v₁ u₂, pairErase v₁ v₂}
      have hFcard : F.card ≤ 4 := by
        have h1 := Finset.card_insert_le (pairErase u₁ u₂)
          {pairErase u₁ v₂, pairErase v₁ u₂, pairErase v₁ v₂}
        have h2 := Finset.card_insert_le (pairErase u₁ v₂) {pairErase v₁ u₂, pairErase v₁ v₂}
        have h3 := Finset.card_insert_le (pairErase v₁ u₂) {pairErase v₁ v₂}
        rw [Finset.card_singleton] at h3
        dsimp [F]; omega
      refine ⟨F, hFcard, ?_⟩
      intro T hT hTim
      have hTc : (T.image f).card = T.card := hTim.trans hT.symm
      rcases eq_pairErase_of_card_sub_two hT hn with ⟨x, y, _, rfl⟩
      have h1_out : (u₁ = x ∨ u₁ = y) ∨ (v₁ = x ∨ v₁ = y) := by
        by_cases hu₁_in : u₁ ∈ pairErase x y
        · right
          exact notMem_pairErase_iff.mp
            (fun hv₁_in => hno_both hTc hu₁v₁ hfu₁v₁ ⟨hu₁_in, hv₁_in⟩)
        · left; exact notMem_pairErase_iff.mp hu₁_in
      have h2_out : (u₂ = x ∨ u₂ = y) ∨ (v₂ = x ∨ v₂ = y) := by
        by_cases hu₂_in : u₂ ∈ pairErase x y
        · right
          exact notMem_pairErase_iff.mp
            (fun hv₂_in => hno_both hTc hu₂v₂ hfu₂v₂ ⟨hu₂_in, hv₂_in⟩)
        · left; exact notMem_pairErase_iff.mp hu₂_in
      dsimp [F]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h1_out with h1u | h1v <;> rcases h2_out with h2u | h2v
      · exact Or.inl (pairErase_eq_of_ne hu₁u₂ h1u h2u)
      · exact Or.inr (Or.inl (pairErase_eq_of_ne hu₁v₂ h1u h2v))
      · exact Or.inr (Or.inr (Or.inl (pairErase_eq_of_ne hu₂v₁.symm h1v h2u)))
      · exact Or.inr (Or.inr (Or.inr (pairErase_eq_of_ne hv₂v₁.symm h1v h2v)))

/-- **Incompressible Corank-2 Dichotomy**:
In any `n`-state semiautomaton (`n ≥ 4`), if `|S| = n - 2`, `M.HasAvoidableState A`, and `S` is
incompressible (`¬ M.IsCompressible S`), then there exists a word of length at most `3` avoiding
`A` from `S`. -/
theorem incompressible_corank_two_avoid_le_three (M : Semiautomaton Q Sigma)
    (hn : 4 ≤ Fintype.card Q)
    {S A : Finset Q} (hS : S.card = Fintype.card Q - 2) (hav : M.HasAvoidableState A)
    (hincomp : ¬ M.IsCompressible S) :
    ∃ w : List Sigma, w.length ≤ 3 ∧ ¬(A ⊆ M.evalSet S w) := by
  have hcard_S : ∀ w : List Sigma, (M.evalSet S w).card = Fintype.card Q - 2 := by
    intro w
    have hle := M.card_evalSet_le S w
    have hnot_lt : ¬ (M.evalSet S w).card < S.card := fun hlt => hincomp ⟨w, hlt⟩
    omega
  have hcard_univ_ge : ∀ w : List Sigma, Fintype.card Q - 2 ≤ (M.evalSet Finset.univ w).card := by
    intro w
    have hsub := Finset.card_le_card (M.evalSet_mono (Finset.subset_univ S) w)
    rw [hcard_S w] at hsub
    exact hsub
  by_cases hex2 : ∃ w₁ : List Sigma, (M.evalSet Finset.univ w₁).card = Fintype.card Q - 2
  · rcases hex2 with ⟨w₁, hw₁⟩
    let f : Q → Q := fun q => M.eval q w₁
    have hf : (Finset.univ.image f).card = Fintype.card Q - 2 := hw₁
    rcases exists_four_transversals_of_card_image_sub_two (f := f) (by omega) hf
      with ⟨F, hFcard, hFmem⟩
    have hS_in_F : ∀ u : List Sigma, M.evalSet S u ∈ F := by
      intro u
      refine hFmem (M.evalSet S u) (hcard_S u) ?_
      have heq : (M.evalSet S u).image f = M.evalSet S (u ++ w₁) := by
        rw [evalSet_append]
        rfl
      rw [heq]
      exact hcard_S (u ++ w₁)
    rcases hav with ⟨q₀, hq₀A, w₀, hw₀⟩
    rcases exists_short_evalSet_of_mem_finset M S (M.evalSet S w₀) F hS_in_F ⟨w₀, rfl⟩
      with ⟨w', hw'_len, hw'_eq⟩
    refine ⟨w', by omega, ?_⟩
    intro hAsub
    have hq₀S : q₀ ∈ M.evalSet S w₀ := hw'_eq ▸ hAsub hq₀A
    exact hw₀ (M.evalSet_mono (Finset.subset_univ S) w₀ hq₀S)
  · push Not at hex2
    have huniv_dich : ∀ w : List Sigma,
        (M.evalSet Finset.univ w).card = Fintype.card Q ∨
        (M.evalSet Finset.univ w).card = Fintype.card Q - 1 := by
      intro w
      have hge := hcard_univ_ge w
      have hne := hex2 w
      have hle : (M.evalSet Finset.univ w).card ≤ Fintype.card Q := by
        simpa using M.card_evalSet_le Finset.univ w
      omega
    rcases exists_noninjective_letter_of_hasAvoidable M hav with ⟨c_star, hc_star⟩
    rcases colliding_pair_of_card_image_pred (f := fun q => M.step q c_star)
      (by simpa [evalSet_singleton] using hc_star) with ⟨u_star, v_star, _, _, hpair_mem⟩
    let F₃ : Finset (Finset Q) :=
      {Finset.univ, Finset.univ.erase u_star, Finset.univ.erase v_star}
    have hF₃_card : F₃.card ≤ 3 := by
      have h1 := Finset.card_insert_le (Finset.univ : Finset Q)
        {Finset.univ.erase u_star, Finset.univ.erase v_star}
      have h2 := Finset.card_insert_le (Finset.univ.erase u_star) {Finset.univ.erase v_star}
      rw [Finset.card_singleton] at h2
      dsimp [F₃]; omega
    have huniv_in_F₃ : ∀ u : List Sigma, M.evalSet Finset.univ u ∈ F₃ := by
      intro u
      dsimp [F₃]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases huniv_dich u with hfull | hpred
      · left
        exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [Finset.card_univ, hfull])
      · right
        rcases eq_univ_erase_of_card_pred hpred (by omega) with ⟨x, hx⟩
        have hstep_le : (M.evalSet Finset.univ (u ++ [c_star])).card ≤ Fintype.card Q - 1 := by
          rw [evalSet_append, hx]
          exact (M.card_evalSet_le _ _).trans (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ])
        have hstep_card : (M.evalSet Finset.univ (u ++ [c_star])).card = Fintype.card Q - 1 := by
          rcases huniv_dich (u ++ [c_star]) with h1 | h2
          · omega
          · exact h2
        rw [evalSet_append, hx, evalSet_singleton] at hstep_card
        rcases hpair_mem x hstep_card with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr hx
    rcases hav with ⟨q₀, hq₀A, w₀, hw₀⟩
    rcases exists_short_evalSet_of_mem_finset M Finset.univ (M.evalSet Finset.univ w₀) F₃
      huniv_in_F₃ ⟨w₀, rfl⟩ with ⟨w', hw'_len, hw'_eq⟩
    refine ⟨w', by omega, ?_⟩
    intro hAsub
    have hq₀_univ : q₀ ∈ M.evalSet Finset.univ w' :=
      M.evalSet_mono (Finset.subset_univ S) w' (hAsub hq₀A)
    rw [hw'_eq] at hq₀_univ
    exact hw₀ hq₀_univ

/-- **Theorem 3 Upper Bound (Corank 2, General Non-Synchronizing Automata)**:
In ANY `n`-state semiautomaton (`n ≥ 4`), for any nonempty `A ⊂ S ⊆ Q` with `|S| = n - 2` and
`M.HasAvoidableState A`, there exists a word `w` of length at most `min (n - |A|) 6` that
either avoids `A` from `S` or compresses `S`. -/
theorem corank_two_general_upper (M : Semiautomaton Q Sigma)
    (hn : 4 ≤ Fintype.card Q)
    {S A : Finset Q} (hAne : A.Nonempty) (hAS : A ⊂ S)
    (hS : S.card = Fintype.card Q - 2) (hav : M.HasAvoidableState A) :
    ∃ w : List Sigma, w.length ≤ min (Fintype.card Q - A.card) 6 ∧ M.AvoidsOrCompresses S A w := by
  by_cases hle : Fintype.card Q - A.card ≤ 6
  · rw [min_eq_left hle]
    exact M.subspace_avoid_or_compress_bound hAne hAS hav
  · rw [min_eq_right (le_of_not_ge hle)]
    by_cases hcomp : M.IsCompressible S
    · rcases M.subset_compress_frankl_bound hcomp with ⟨w, hlen, hw⟩
      have hk : Fintype.card Q - S.card + 2 = 4 := by omega
      rw [hk] at hlen
      have hc4 : Nat.choose 4 2 = 6 := by decide
      rw [hc4] at hlen
      exact ⟨w, hlen, Or.inr hw⟩
    · rcases M.incompressible_corank_two_avoid_le_three hn hS hav hcomp with ⟨w, hlen, hw⟩
      exact ⟨w, by omega, Or.inl hw⟩

end HighCorank

end Semiautomaton

end AvoidCompress

end
