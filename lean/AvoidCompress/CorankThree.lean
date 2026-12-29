module

public import AvoidCompress.CorankTwoAndClassification

@[expose] public section

/-!
# Cycle-Spliced Corank-3 Extremal Families and Complete Exact Classification up to `n ≤ 9`

This module extends universal cycle-splicing to Corank 3 (`|S| = n - 3`) and establishes the
complete exact classification of `f_{sc,2}(n, s, a)` and `f_{sync}(n, s, a)` across all `84`
parameter triples for `2 ≤ n ≤ 8` and all `120` parameter triples for `2 ≤ n ≤ 9`:

1. **Generic Cycle-Exit Synchronizability Criterion (`splicedFromNat_synchronizing_of_out_exit`)**:
   Uniformly proves synchronizability across all `n ≥ n₀` whenever `[n₀]` splits into an
   `α₀`-invariant outer set `isOut` (`⊆ [n₀] \ {q_star}`) and a single spliced `α`-cycle exiting
   to `isOut` at `e_star` under `β`.
2. **Infinite Binary SC+Sync Corank-3 Families**:
   - `w8Spliced` (`n ≥ 8`, `q_star = 5`, threshold `7` for `1 ≤ a ≤ n - 7`);
   - `w9Spliced` (`n ≥ 9`, `q_star = 6`, threshold `8` for `1 ≤ a ≤ n - 8`);
   - `w10Spliced` (`n ≥ 10`, `q_star = 7`, threshold `9` for `1 ≤ a ≤ n - 9`).
3. **Corank-3 Theorem (`theorem_corank_three_exact_le_nine`, `theorem_corank_three_bounds_ge_ten`)**:
   - Exact universal equality `f_{sc,2}(n, n - 3, a) = f_{sync}(n, n - 3, a) = f_{gen}(n, n - 3, a)
     = n - a` whenever `4 ≤ n - a ≤ 9`;
   - Tight two-sided bounds `9 ≤ f_{sc,2}(n, n - 3, a) ≤ f_{sync}(n, n - 3, a) ≤ 10` whenever
     `n - a ≥ 10` (`n ≥ 11`, `1 ≤ a ≤ n - 10`).
4. **Complete Classifications (`theorem5_complete_classification_le_eight` for all 84 triples with
   `2 ≤ n ≤ 8`, and `theorem5_complete_classification_le_nine` for all 120 triples with
   `2 ≤ n ≤ 9`)**.
-/

namespace AvoidCompress

/-! ## Hub Criterion for Strong Connectivity and Generic Cycle-Exit Synchronizability -/

private theorem stronglyConnected_of_hub {n₀ : ℕ} (hn₀ : 0 < n₀)
    (M : Semiautomaton (Fin n₀) Bool) (d : ℕ)
    (hto : ∀ p : Fin n₀, existsWordBelow d (fun w => M.eval p w == ⟨0, hn₀⟩) = true)
    (hfrom : ∀ q : Fin n₀, existsWordBelow d (fun w => M.eval ⟨0, hn₀⟩ w == q) = true) :
    M.IsStronglyConnected := by
  intro p q
  rcases (existsWordBelow_iff d _).mp (hto p) with ⟨w₁, _, hw₁⟩
  rcases (existsWordBelow_iff d _).mp (hfrom q) with ⟨w₂, _, hw₂⟩
  refine ⟨w₁ ++ w₂, ?_⟩
  rw [Semiautomaton.eval_append, beq_iff_eq.mp hw₁, beq_iff_eq.mp hw₂]

/-- Generic synchronizability theorem for `splicedFromNat` when `[n₀]` decomposes into an
`α₀`-invariant subset `isOut` (`⊆ [n₀] \ {q_star}`) and an `α`-cycle exiting at `e_star` via `β`. -/
theorem splicedFromNat_synchronizing_of_out_exit {n₀ : ℕ}
    {alpha₀ beta₀ : ℕ → ℕ} {q_star e_star : ℕ} {isOut : ℕ → Bool}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀)
    (hq : q_star < n₀) (he : e_star < n₀) (he_ne_q : e_star ≠ q_star)
    (hout_lt : ∀ x : ℕ, isOut x = true → x < n₀ ∧ x ≠ q_star)
    (hout_alpha : ∀ i : Fin n₀, isOut i.1 = true → isOut (alpha₀ i.1) = true)
    (hq_next : isOut (alpha₀ q_star) = false ∧ alpha₀ q_star ≠ q_star)
    (hin_to_e : ∀ i : Fin n₀, isOut i.1 = false → i.1 ≠ q_star →
      ∃ t : ℕ,
        safeBaseRun (baseFromNat n₀ alpha₀ beta₀ hα hβ) ⟨q_star, hq⟩ i
          (List.replicate t false) = true ∧
        ((baseFromNat n₀ alpha₀ beta₀ hα hβ).eval i (List.replicate t false)).1 = e_star)
    (he_out_false : isOut e_star = false)
    (he_beta_out : isOut (beta₀ e_star) = true)
    (hin_beta_stay : ∀ i : Fin n₀, isOut i.1 = false → i.1 ≠ e_star → isOut (beta₀ i.1) = false)
    (hsafe_lt : ∀ u v : Fin n₀, u.1 < v.1 → u.1 ≠ q_star → v.1 ≠ q_star →
      ∃ w : List Bool,
        safeBaseRun (baseFromNat n₀ alpha₀ beta₀ hα hβ) ⟨q_star, hq⟩ u w = true ∧
        safeBaseRun (baseFromNat n₀ alpha₀ beta₀ hα hβ) ⟨q_star, hq⟩ v w = true ∧
        (baseFromNat n₀ alpha₀ beta₀ hα hβ).eval u w =
          (baseFromNat n₀ alpha₀ beta₀ hα hβ).eval v w)
    {n : ℕ} (hn : n₀ ≤ n) :
    (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).IsSynchronizing := by
  let M := splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn
  have : Nonempty (Fin n) := ⟨⟨q_star, lt_of_lt_of_le hq hn⟩⟩
  rw [Semiautomaton.isSynchronizing_iff_pairsSynchronizable]
  have hmerge_base_nonq : ∀ p q : Fin n, p.1 < n₀ → p.1 ≠ q_star → q.1 < n₀ → q.1 ≠ q_star →
      ∃ w : List Bool, M.eval p w = M.eval q w := by
    intro p q hp₀ hpq hq₀ hqq
    by_cases heq : p.1 = q.1
    · exact ⟨[], Fin.ext heq⟩
    · by_cases hlt : p.1 < q.1
      · let u : Fin n₀ := ⟨p.1, hp₀⟩
        let v : Fin n₀ := ⟨q.1, hq₀⟩
        rcases hsafe_lt u v hlt hpq hqq with ⟨w, hsu, hsv, hmer⟩
        have hpu : p = Fin.castLE hn u := Fin.ext rfl
        have hqv : q = Fin.castLE hn v := Fin.ext rfl
        refine ⟨w, ?_⟩
        rw [hpu, hqv]
        change (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval (Fin.castLE hn u) w =
          (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval (Fin.castLE hn v) w
        rw [splicedFromNat_eval_of_safeBaseRun hα hβ hq hn w u hsu,
          splicedFromNat_eval_of_safeBaseRun hα hβ hq hn w v hsv]
        exact congr_arg (Fin.castLE hn) hmer
      · have hgt : q.1 < p.1 := by omega
        let u : Fin n₀ := ⟨q.1, hq₀⟩
        let v : Fin n₀ := ⟨p.1, hp₀⟩
        rcases hsafe_lt u v hgt hqq hpq with ⟨w, hsu, hsv, hmer⟩
        have hqu : q = Fin.castLE hn u := Fin.ext rfl
        have hpv : p = Fin.castLE hn v := Fin.ext rfl
        refine ⟨w, ?_⟩
        rw [hpv, hqu]
        change (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval (Fin.castLE hn v) w =
          (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval (Fin.castLE hn u) w
        rw [splicedFromNat_eval_of_safeBaseRun hα hβ hq hn w v hsv,
          splicedFromNat_eval_of_safeBaseRun hα hβ hq hn w u hsu]
        exact congr_arg (Fin.castLE hn) hmer.symm
  have hout_false_inv : ∀ (t : ℕ) {i : Fin n},
      isOut i.1 = true → isOut (M.eval i (List.replicate t false)).1 = true := by
    intro t
    induction t with
    | zero => intro _ hi; exact hi
    | succ t ih =>
        intro i hi
        rw [Semiautomaton.eval_replicate_succ]
        refine ih ?_
        rcases hout_lt i.1 hi with ⟨hi_lt, hi_ne⟩
        have hst : (M.step i false).1 = alpha₀ i.1 := by
          change ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step i false).1 = _
          rw [splicedFromNat_step_false_val]
          simp [hi_lt, hi_ne]
        rw [hst]
        exact hout_alpha ⟨i.1, hi_lt⟩ hi
  have hbase_to_e : ∀ u : Fin n₀, isOut u.1 = false → u.1 ≠ q_star →
      ∃ t : ℕ, M.eval (Fin.castLE hn u) (List.replicate t false) =
        ⟨e_star, lt_of_lt_of_le he hn⟩ := by
    intro u hu_in hu_ne
    rcases hin_to_e u hu_in hu_ne with ⟨t, hsafe, hev⟩
    refine ⟨t, ?_⟩
    have hrun := splicedFromNat_eval_of_safeBaseRun hα hβ hq hn (List.replicate t false) u hsafe
    change (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval
      (Fin.castLE hn u) (List.replicate t false) = _
    rw [hrun]
    exact Fin.ext hev
  have hto_e : ∀ {i : Fin n}, isOut i.1 = false →
      ∃ t : ℕ, M.eval i (List.replicate t false) = ⟨e_star, lt_of_lt_of_le he hn⟩ := by
    intro i hi_in
    by_cases hi_lt : i.1 < n₀
    · by_cases hi_eq : i.1 = q_star
      · let u_next : Fin n₀ := ⟨alpha₀ q_star, hα q_star hq⟩
        rcases hbase_to_e u_next hq_next.1 hq_next.2 with ⟨t₂, ht₂⟩
        refine ⟨(n - n₀ + 1) + t₂, ?_⟩
        rw [List.replicate_add, Semiautomaton.eval_append]
        have hiq : i = ⟨q_star, lt_of_lt_of_le hq hn⟩ := Fin.ext hi_eq
        rw [hiq]
        have hj : M.eval ⟨q_star, lt_of_lt_of_le hq hn⟩ (List.replicate (n - n₀ + 1) false) =
            Fin.castLE hn u_next := by
          have hj0 := splicedFromNat_eval_qstar_jump hα hβ hq hn
          exact hj0
        rw [hj, ht₂]
      · rcases hbase_to_e ⟨i.1, hi_lt⟩ hi_in hi_eq with ⟨t, ht⟩
        have hic : i = Fin.castLE hn ⟨i.1, hi_lt⟩ := Fin.ext rfl
        rw [hic]
        exact ⟨t, ht⟩
    · have hi_ge : n₀ ≤ i.1 := Nat.le_of_not_lt hi_lt
      let u_next : Fin n₀ := ⟨alpha₀ q_star, hα q_star hq⟩
      rcases hbase_to_e u_next hq_next.1 hq_next.2 with ⟨t₂, ht₂⟩
      refine ⟨((n - 1 - i.1) + 1) + t₂, ?_⟩
      rw [List.replicate_add, Semiautomaton.eval_append, Semiautomaton.eval_replicate_succ']
      have ht1 : M.eval i (List.replicate (n - 1 - i.1) false) = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        have hc := splicedFromNat_eval_tail_false hα hβ hq hn
          (x := i.1) (t := n - 1 - i.1) hi_ge (by omega)
        dsimp [M] at hc ⊢; omega
      rw [ht1]
      have ht_step : M.step ⟨n - 1, by omega⟩ false = Fin.castLE hn u_next := by
        apply Fin.ext
        change ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step ⟨n - 1, _⟩ false).1 =
          alpha₀ q_star
        rw [splicedFromNat_step_false_val]; dsimp
        have hn1 : ¬ (n - 1 < n₀) := by omega
        have hn2 : ¬ (n - 1 + 1 < n) := by omega
        simp [hn1, hn2]
      rw [ht_step, ht₂]
  have hmerge_in_out : ∀ x y : Fin n, isOut x.1 = false → isOut y.1 = true →
      ∃ w : List Bool, M.eval x w = M.eval y w := by
    intro x y hx hy
    rcases hto_e hx with ⟨t, ht⟩
    let w₁ := List.replicate t false
    have hy' : isOut (M.eval y w₁).1 = true := hout_false_inv t hy
    rcases hout_lt _ hy' with ⟨hy_lt, hy_ne⟩
    rcases hmerge_base_nonq ⟨e_star, lt_of_lt_of_le he hn⟩ (M.eval y w₁)
      he he_ne_q hy_lt hy_ne with ⟨w₂, hw₂⟩
    refine ⟨w₁ ++ w₂, ?_⟩
    rw [Semiautomaton.eval_append, Semiautomaton.eval_append, ht, hw₂]
  intro p q
  cases hp : isOut p.1
  · cases hq_out : isOut q.1
    · rcases hto_e hp with ⟨t, ht⟩
      let w₁ := List.replicate t false
      let q₁ := M.eval q w₁
      by_cases hq1_eq : q₁ = ⟨e_star, lt_of_lt_of_le he hn⟩
      · exact ⟨w₁, ht.trans hq1_eq.symm⟩
      · cases hq1_out : isOut q₁.1
        · have hse : isOut (M.step ⟨e_star, lt_of_lt_of_le he hn⟩ true).1 = true := by
            have hval : (M.step ⟨e_star, lt_of_lt_of_le he hn⟩ true).1 = beta₀ e_star := by
              change ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step _ true).1 = _
              rw [splicedFromNat_step_true_val]; simp [he]
            rw [hval]; exact he_beta_out
          have hsq1 : isOut (M.step q₁ true).1 = false := by
            by_cases hq1_lt : q₁.1 < n₀
            · have hval : (M.step q₁ true).1 = beta₀ q₁.1 := by
                change ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step _ true).1 = _
                rw [splicedFromNat_step_true_val]; simp [hq1_lt]
              rw [hval]
              have hne_e : q₁.1 ≠ e_star := fun h => hq1_eq (Fin.ext h)
              exact hin_beta_stay ⟨q₁.1, hq1_lt⟩ hq1_out hne_e
            · have hval : (M.step q₁ true).1 = q₁.1 := by
                change ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step _ true).1 = _
                rw [splicedFromNat_step_true_val]; simp [hq1_lt]
              rw [hval]; exact hq1_out
          rcases hmerge_in_out (M.step q₁ true) (M.step ⟨e_star, lt_of_lt_of_le he hn⟩ true)
            hsq1 hse with ⟨w₂, hw₂⟩
          refine ⟨(w₁ ++ [true]) ++ w₂, ?_⟩
          rw [Semiautomaton.eval_append, Semiautomaton.eval_append,
            Semiautomaton.eval_append, Semiautomaton.eval_append]
          change M.eval (M.eval (M.eval p w₁) [true]) w₂ = M.eval (M.eval q₁ [true]) w₂
          rw [ht, Semiautomaton.eval_singleton, Semiautomaton.eval_singleton, hw₂.symm]
        · rcases hmerge_in_out ⟨e_star, lt_of_lt_of_le he hn⟩ q₁ he_out_false hq1_out
            with ⟨w₂, hw₂⟩
          exact ⟨w₁ ++ w₂, by rw [Semiautomaton.eval_append, Semiautomaton.eval_append, ht, hw₂]⟩
    · exact hmerge_in_out p q hp hq_out
  · cases hq_out : isOut q.1
    · rcases hmerge_in_out q p hq_out hp with ⟨w, hw⟩
      exact ⟨w, hw.symm⟩
    · rcases hout_lt _ hp with ⟨hp_lt, hp_ne⟩
      rcases hout_lt _ hq_out with ⟨hq_lt, hq_ne⟩
      exact hmerge_base_nonq p q hp_lt hp_ne hq_lt hq_ne

/-! ## Corank-3 Spliced Family 1: `w8Spliced` (`n ≥ 8`, `d = 7`, `1 ≤ a ≤ n - 7`) -/

def w8Alpha : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 6
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | _ => 1

def w8Beta : ℕ → ℕ
  | 0 => 4
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | 6 => 7
  | _ => 0

theorem w8Alpha_lt (i : ℕ) (_hi : i < 8) : w8Alpha i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | _ + 7 => simp [w8Alpha]

theorem w8Beta_lt (i : ℕ) (_hi : i < 8) : w8Beta i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | _ + 7 => simp [w8Beta]

def baseW8 : Semiautomaton (Fin 8) Bool :=
  baseFromNat 8 w8Alpha w8Beta w8Alpha_lt w8Beta_lt

def w8Spliced (n : ℕ) (hn : 8 ≤ n) : Semiautomaton (Fin n) Bool :=
  splicedFromNat 8 w8Alpha w8Beta 5 w8Alpha_lt w8Beta_lt (by decide) n hn

theorem baseW8_stronglyConnected : baseW8.IsStronglyConnected :=
  stronglyConnected_of_hub (by decide) baseW8 7 (by decide) (by decide)

theorem w8Spliced_stronglyConnected {n : ℕ} (hn : 8 ≤ n) :
    (w8Spliced n hn).IsStronglyConnected :=
  splicedFromNat_stronglyConnected w8Alpha_lt w8Beta_lt (by decide) baseW8_stronglyConnected hn

private def isW8OutB (x : ℕ) : Bool :=
  x == 0 || x == 1 || x == 2 || x == 3 || x == 6 || x == 7

private def w8SafeWord : ℕ → ℕ → List Bool
  | 0, 1 => [true, true, false, false, false, false, true]
  | 0, 2 => [true, true, true, false, false, true, false, false, true]
  | 0, 3 => [false, true, true, true, false, false, true, false, false, true]
  | 0, 4 => [true, true, false, false, true, false, false, true]
  | 0, 6 => [false, false, true, true, false, false, false, false, true]
  | 0, 7 => [false, true, true, false, false, false, false, true]
  | 1, 2 => [false, false, true]
  | 1, 3 => [true, false, false, true]
  | 1, 4 => [true, false, false, false, false, true]
  | 1, 6 => [false, false, false, false, true]
  | 1, 7 => [false, true, false, false, true]
  | 2, 3 => [false, false, false, false, true, false, false, true]
  | 2, 4 => [true, false, false, true, true, false, false, false, false, true]
  | 2, 6 => [false, false, false, true, false, false, true]
  | 2, 7 => [true]
  | 3, 4 => [true, false, false, false, true, false, false, true]
  | 3, 6 => [false, true]
  | 3, 7 => [false, false, false, true]
  | 4, 6 => [true, false, false, true, false, false, true]
  | 4, 7 => [true, false, false, true, true, false, false, false, false, true]
  | 6, 7 => [false, false, true, false, false, true]
  | _, _ => []

private theorem baseW8_safe_lt_dec :
    ∀ u v : Fin 8, u.1 < v.1 → u.1 ≠ 5 → v.1 ≠ 5 →
      (safeBaseRun baseW8 ⟨5, by decide⟩ u (w8SafeWord u.1 v.1) &&
       safeBaseRun baseW8 ⟨5, by decide⟩ v (w8SafeWord u.1 v.1) &&
       (baseW8.eval u (w8SafeWord u.1 v.1) == baseW8.eval v (w8SafeWord u.1 v.1))) = true := by
  decide

private theorem baseW8_in_to_e_dec :
    ∀ i : Fin 8, isW8OutB i.1 = false → i.1 ≠ 5 →
      ((safeBaseRun baseW8 ⟨5, by decide⟩ i [] && ((baseW8.eval i []).1 == 4)) ||
       (safeBaseRun baseW8 ⟨5, by decide⟩ i [false] && ((baseW8.eval i [false]).1 == 4))) = true := by
  decide

theorem w8Spliced_synchronizing {n : ℕ} (hn : 8 ≤ n) :
    (w8Spliced n hn).IsSynchronizing := by
  refine splicedFromNat_synchronizing_of_out_exit (isOut := isW8OutB) (e_star := 4)
    w8Alpha_lt w8Beta_lt (by decide) (by decide) (by decide) ?_ (by decide) (by decide) ?_
    (by decide) (by decide) (by decide) ?_ hn
  · intro x hx
    simp only [isW8OutB, Bool.or_eq_true, beq_iff_eq] at hx
    omega
  · intro i hi1 hi2
    have hd := baseW8_in_to_e_dec i hi1 hi2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · intro u v hlt hu hv
    have hd := baseW8_safe_lt_dec u v hlt hu hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact ⟨w8SafeWord u.1 v.1, hd.1.1, hd.1.2, hd.2⟩

private def w8BaseS0 : Finset (Fin 8) :=
  {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}

private theorem baseW8_lower_dec :
    allWordsBelow 7 (fun w =>
      ((baseW8.evalSet w8BaseS0 w).card == w8BaseS0.card) &&
      decide (⟨5, by decide⟩ ∈ baseW8.evalSet w8BaseS0 w)) = true := by
  decide

theorem w8Spliced_corank_three_lower {n a : ℕ} (hn : 8 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 7) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n - 3 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 7 → ¬ M.AvoidsOrCompresses S A w := by
  have hS0_card : w8BaseS0.card = 5 := by decide
  have hlow := splicedFromNat_avoid_compress_lower w8Alpha_lt w8Beta_lt (q_star := 5) (by decide)
    w8BaseS0 (by rw [hS0_card]; decide) (by decide) baseW8_lower_dec hn ha1 (by omega)
  rcases hlow with ⟨hSc, hAc, hAne, hAS, hno⟩
  refine ⟨w8Spliced n hn, _, _, w8Spliced_stronglyConnected hn, w8Spliced_synchronizing hn,
    by rw [hSc, hS0_card]; omega, hAc, hAne, hAS, hno⟩

/-! ## Corank-3 Spliced Family 2: `w9Spliced` (`n ≥ 9`, `d = 8`, `1 ≤ a ≤ n - 8`) -/

def w9Alpha : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 5
  | 3 => 0
  | 4 => 8
  | 5 => 2
  | 6 => 4
  | 7 => 7
  | _ => 6

def w9Beta : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 4
  | 3 => 3
  | 4 => 8
  | 5 => 0
  | 6 => 6
  | 7 => 1
  | _ => 2

theorem w9Alpha_lt (i : ℕ) (_hi : i < 9) : w9Alpha i < 9 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _ + 8 => simp [w9Alpha]

theorem w9Beta_lt (i : ℕ) (_hi : i < 9) : w9Beta i < 9 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _ + 8 => simp [w9Beta]

def baseW9 : Semiautomaton (Fin 9) Bool :=
  baseFromNat 9 w9Alpha w9Beta w9Alpha_lt w9Beta_lt

def w9Spliced (n : ℕ) (hn : 9 ≤ n) : Semiautomaton (Fin n) Bool :=
  splicedFromNat 9 w9Alpha w9Beta 6 w9Alpha_lt w9Beta_lt (by decide) n hn

theorem baseW9_stronglyConnected : baseW9.IsStronglyConnected :=
  stronglyConnected_of_hub (by decide) baseW9 8 (by decide) (by decide)

theorem w9Spliced_stronglyConnected {n : ℕ} (hn : 9 ≤ n) :
    (w9Spliced n hn).IsStronglyConnected :=
  splicedFromNat_stronglyConnected w9Alpha_lt w9Beta_lt (by decide) baseW9_stronglyConnected hn

private def isW9OutB (x : ℕ) : Bool :=
  x == 0 || x == 1 || x == 2 || x == 3 || x == 5 || x == 7

private def w9SafeWord : ℕ → ℕ → List Bool
  | 0, 1 => [true, false, true, false, true, false, true, false, true, true, true, false, true]
  | 0, 2 => [false, true, true, true, false, true]
  | 0, 3 => [true, true, false, true]
  | 0, 4 => [true, true, true, false, true, false, true, false, true, true, true, false, true]
  | 0, 5 => [true, true, false, true, false, true, false, true, false, true, true, true, false, true]
  | 0, 7 => [true]
  | 0, 8 => [true, true, true, true, true, false, true, false, true, false, true, true, true, false, true]
  | 1, 2 => [true, true, true, true, false, true, false, true, false, true, true, true, false, true]
  | 1, 3 => [true, false, true]
  | 1, 4 => [false, true, false, true, false, true, true, true, false, true]
  | 1, 5 => [false]
  | 1, 7 => [false, true, false, true, false, true, false, true, true, true, false, true]
  | 1, 8 => [true, true, false, true, false, true, false, true, true, true, false, true]
  | 2, 3 => [false, true, true, false, true, false, true, false, true, false, true, true, true, false, true]
  | 2, 4 => [false, true, false, true, true, true, false, true]
  | 2, 5 => [true, true, true, true, false, true, false, true, false, true, true, true, false, true]
  | 2, 7 => [true, false, true, false, true, false, true, true, true, false, true]
  | 2, 8 => [true, false, true, false, true, true, true, false, true]
  | 3, 4 => [false, true, true, true, true, true, false, true, false, true, false, true, true, true, false, true]
  | 3, 5 => [true, true, true, false, true]
  | 3, 7 => [false, true]
  | 3, 8 => [true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true]
  | 4, 5 => [false, true, false, true, false, true, true, true, false, true]
  | 4, 7 => [true, true, true, false, true, false, true, false, true, true, true, false, true]
  | 4, 8 => [true, true, false, true, false, true, true, true, false, true]
  | 5, 7 => [false, true, false, true, false, true, false, true, true, true, false, true]
  | 5, 8 => [true, false, true, true, true, false, true]
  | 7, 8 => [true, true, true, true, true, false, true, false, true, false, true, true, true, false, true]
  | _, _ => []

private theorem baseW9_safe_lt_dec :
    ∀ u v : Fin 9, u.1 < v.1 → u.1 ≠ 6 → v.1 ≠ 6 →
      (safeBaseRun baseW9 ⟨6, by decide⟩ u (w9SafeWord u.1 v.1) &&
       safeBaseRun baseW9 ⟨6, by decide⟩ v (w9SafeWord u.1 v.1) &&
       (baseW9.eval u (w9SafeWord u.1 v.1) == baseW9.eval v (w9SafeWord u.1 v.1))) = true := by
  decide

private theorem baseW9_in_to_e_dec :
    ∀ i : Fin 9, isW9OutB i.1 = false → i.1 ≠ 6 →
      ((safeBaseRun baseW9 ⟨6, by decide⟩ i [] && ((baseW9.eval i []).1 == 8)) ||
       (safeBaseRun baseW9 ⟨6, by decide⟩ i [false] && ((baseW9.eval i [false]).1 == 8))) = true := by
  decide

theorem w9Spliced_synchronizing {n : ℕ} (hn : 9 ≤ n) :
    (w9Spliced n hn).IsSynchronizing := by
  refine splicedFromNat_synchronizing_of_out_exit (isOut := isW9OutB) (e_star := 8)
    w9Alpha_lt w9Beta_lt (by decide) (by decide) (by decide) ?_ (by decide) (by decide) ?_
    (by decide) (by decide) (by decide) ?_ hn
  · intro x hx
    simp only [isW9OutB, Bool.or_eq_true, beq_iff_eq] at hx
    omega
  · intro i hi1 hi2
    have hd := baseW9_in_to_e_dec i hi1 hi2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · intro u v hlt hu hv
    have hd := baseW9_safe_lt_dec u v hlt hu hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact ⟨w9SafeWord u.1 v.1, hd.1.1, hd.1.2, hd.2⟩

private def w9BaseS0 : Finset (Fin 9) :=
  {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩}

private theorem baseW9_lower_dec :
    allWordsBelow 8 (fun w =>
      ((baseW9.evalSet w9BaseS0 w).card == w9BaseS0.card) &&
      decide (⟨6, by decide⟩ ∈ baseW9.evalSet w9BaseS0 w)) = true := by
  decide

theorem w9Spliced_corank_three_lower {n a : ℕ} (hn : 9 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 8) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n - 3 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 8 → ¬ M.AvoidsOrCompresses S A w := by
  have hS0_card : w9BaseS0.card = 6 := by decide
  have hlow := splicedFromNat_avoid_compress_lower w9Alpha_lt w9Beta_lt (q_star := 6) (by decide)
    w9BaseS0 (by rw [hS0_card]; decide) (by decide) baseW9_lower_dec hn ha1 (by omega)
  rcases hlow with ⟨hSc, hAc, hAne, hAS, hno⟩
  refine ⟨w9Spliced n hn, _, _, w9Spliced_stronglyConnected hn, w9Spliced_synchronizing hn,
    by rw [hSc, hS0_card]; omega, hAc, hAne, hAS, hno⟩

/-! ## Corank-3 Spliced Family 3: `w10Spliced` (`n ≥ 10`, `d = 9`, `1 ≤ a ≤ n - 9`) -/

def w10Alpha : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 9
  | 3 => 4
  | 4 => 2
  | 5 => 7
  | 6 => 0
  | 7 => 1
  | 8 => 8
  | _ => 3

def w10Beta : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 8
  | 3 => 3
  | 4 => 0
  | 5 => 6
  | 6 => 1
  | 7 => 7
  | 8 => 2
  | _ => 0

theorem w10Alpha_lt (i : ℕ) (_hi : i < 10) : w10Alpha i < 10 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => simp [w10Alpha]

theorem w10Beta_lt (i : ℕ) (_hi : i < 10) : w10Beta i < 10 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => simp [w10Beta]

def baseW10 : Semiautomaton (Fin 10) Bool :=
  baseFromNat 10 w10Alpha w10Beta w10Alpha_lt w10Beta_lt

def w10Spliced (n : ℕ) (hn : 10 ≤ n) : Semiautomaton (Fin n) Bool :=
  splicedFromNat 10 w10Alpha w10Beta 7 w10Alpha_lt w10Beta_lt (by decide) n hn

theorem baseW10_stronglyConnected : baseW10.IsStronglyConnected :=
  stronglyConnected_of_hub (by decide) baseW10 9 (by decide) (by decide)

theorem w10Spliced_stronglyConnected {n : ℕ} (hn : 10 ≤ n) :
    (w10Spliced n hn).IsStronglyConnected :=
  splicedFromNat_stronglyConnected w10Alpha_lt w10Beta_lt (by decide) baseW10_stronglyConnected hn

private def isW10OutB (x : ℕ) : Bool :=
  x == 0 || x == 2 || x == 3 || x == 4 || x == 6 || x == 8 || x == 9

private def w10SafeWord : ℕ → ℕ → List Bool
  | 0, 1 => [false, true, false, true, false, true, false, false, false, true, false, true]
  | 0, 2 => [true, false, false, false, true, false, true]
  | 0, 3 => [false, false, true, false, false, false, true, false, true]
  | 0, 4 => [false, false, false, true, false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 0, 5 => [true, false, true, false, false, false, true, false, true]
  | 0, 6 => [true, true, true, false, true, false, false, false, true, false, true]
  | 0, 8 => [true, false, false, true, false, false, true, false, false, false, true, false, true]
  | 0, 9 => [false, true, false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 1, 2 => [false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 1, 3 => [false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 1, 4 => [true, true, false, true, false, false, false, true, false, true]
  | 1, 5 => [true, true, false, true, false, true, false, false, false, true, false, true]
  | 1, 6 => [false, true, false, true, false, false, false, true, false, true]
  | 1, 8 => [true, true, false, true, false, false, true, false, false, true, false, false, false, true, false, true]
  | 1, 9 => [true, true, false, true, false, false, false, true, false, true]
  | 2, 3 => [false, true]
  | 2, 4 => [false, false, true, false, false, true, false, false, false, true, false, true]
  | 2, 5 => [true, false, true, false, false, true, false, false, true, false, false, false, true, false, true]
  | 2, 6 => [false, false, true, false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 2, 8 => [false, false, true, false, true]
  | 2, 9 => [false, true, false, false, true, false, false, false, true, false, true]
  | 3, 4 => [true, false, false, true, false, false, false, true, false, true]
  | 3, 5 => [true, true, false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 3, 6 => [true, false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 3, 8 => [true, false, true]
  | 3, 9 => [true, false, false, true, false, false, false, true, false, true]
  | 4, 5 => [true, true, true, true, false, true, false, false, false, true, false, true]
  | 4, 6 => [false, true, false, false, false, true, false, true]
  | 4, 8 => [false, false, false, true, false, true]
  | 4, 9 => [true]
  | 5, 6 => [true, false, true, false, true, false, false, false, true, false, true]
  | 5, 8 => [true, false, false, true, false, true, true, true, true, false, true, false, false, false, true, false, true]
  | 5, 9 => [true, true, true, true, false, true, false, false, false, true, false, true]
  | 6, 8 => [false, true, false, false, true, false, false, true, false, false, false, true, false, true]
  | 6, 9 => [false, false, false, true, false, false, false, true, false, true]
  | 8, 9 => [false, true, false, true]
  | _, _ => []

private theorem baseW10_safe_lt_dec :
    ∀ u v : Fin 10, u.1 < v.1 → u.1 ≠ 7 → v.1 ≠ 7 →
      (safeBaseRun baseW10 ⟨7, by decide⟩ u (w10SafeWord u.1 v.1) &&
       safeBaseRun baseW10 ⟨7, by decide⟩ v (w10SafeWord u.1 v.1) &&
       (baseW10.eval u (w10SafeWord u.1 v.1) == baseW10.eval v (w10SafeWord u.1 v.1))) = true := by
  decide

private theorem baseW10_in_to_e_dec :
    ∀ i : Fin 10, isW10OutB i.1 = false → i.1 ≠ 7 →
      ((safeBaseRun baseW10 ⟨7, by decide⟩ i [] && ((baseW10.eval i []).1 == 5)) ||
       (safeBaseRun baseW10 ⟨7, by decide⟩ i [false] && ((baseW10.eval i [false]).1 == 5))) = true := by
  decide

theorem w10Spliced_synchronizing {n : ℕ} (hn : 10 ≤ n) :
    (w10Spliced n hn).IsSynchronizing := by
  refine splicedFromNat_synchronizing_of_out_exit (isOut := isW10OutB) (e_star := 5)
    w10Alpha_lt w10Beta_lt (by decide) (by decide) (by decide) ?_ (by decide) (by decide) ?_
    (by decide) (by decide) (by decide) ?_ hn
  · intro x hx
    simp only [isW10OutB, Bool.or_eq_true, beq_iff_eq] at hx
    omega
  · intro i hi1 hi2
    have hd := baseW10_in_to_e_dec i hi1 hi2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · intro u v hlt hu hv
    have hd := baseW10_safe_lt_dec u v hlt hu hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    exact ⟨w10SafeWord u.1 v.1, hd.1.1, hd.1.2, hd.2⟩

private def w10BaseS0 : Finset (Fin 10) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩,
   ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩}

private theorem baseW10_lower_dec :
    allWordsBelow 9 (fun w =>
      ((baseW10.evalSet w10BaseS0 w).card == w10BaseS0.card) &&
      decide (⟨7, by decide⟩ ∈ baseW10.evalSet w10BaseS0 w)) = true := by
  decide

theorem w10Spliced_corank_three_lower {n a : ℕ} (hn : 10 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 9) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n - 3 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 9 → ¬ M.AvoidsOrCompresses S A w := by
  have hS0_card : w10BaseS0.card = 7 := by decide
  have hlow := splicedFromNat_avoid_compress_lower w10Alpha_lt w10Beta_lt (q_star := 7) (by decide)
    w10BaseS0 (by rw [hS0_card]; decide) (by decide) baseW10_lower_dec hn ha1 (by omega)
  rcases hlow with ⟨hSc, hAc, hAne, hAS, hno⟩
  refine ⟨w10Spliced n hn, _, _, w10Spliced_stronglyConnected hn, w10Spliced_synchronizing hn,
    by rw [hSc, hS0_card]; omega, hAc, hAne, hAS, hno⟩

/-! ## Corank-4 Witness at `(9, 5, 1)` Achieving `8 = n - a` -/

def w9Gap4Alpha : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 4
  | 4 => 2
  | 5 => 3
  | 6 => 7
  | 7 => 0
  | _ => 8

def w9Gap4Beta : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 8
  | 3 => 4
  | 4 => 6
  | 5 => 3
  | 6 => 3
  | 7 => 0
  | _ => 2

theorem w9Gap4Alpha_lt (i : ℕ) (_hi : i < 9) : w9Gap4Alpha i < 9 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _ + 8 => simp [w9Gap4Alpha]

theorem w9Gap4Beta_lt (i : ℕ) (_hi : i < 9) : w9Gap4Beta i < 9 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _ + 8 => simp [w9Gap4Beta]

def baseW9Gap4 : Semiautomaton (Fin 9) Bool :=
  baseFromNat 9 w9Gap4Alpha w9Gap4Beta w9Gap4Alpha_lt w9Gap4Beta_lt

theorem baseW9Gap4_stronglyConnected : baseW9Gap4.IsStronglyConnected :=
  stronglyConnected_of_hub (by decide) baseW9Gap4 9 (by decide) (by decide)

private def w9Gap4ResetWord : List Bool :=
  [true, false, false, true, false, false, true, false, true, false,
   true, false, false, false, false, true, true, false, false, false, false]

theorem baseW9Gap4_synchronizing : baseW9Gap4.IsSynchronizing := by
  refine ⟨w9Gap4ResetWord, ?_⟩
  decide

private def w9Gap4S : Finset (Fin 9) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩}

private def w9Gap4A : Finset (Fin 9) :=
  {⟨8, by decide⟩}

private theorem baseW9Gap4_lower_dec :
    allWordsBelow 8 (fun w =>
      ((baseW9Gap4.evalSet w9Gap4S w).card == w9Gap4S.card) &&
      decide (⟨8, by decide⟩ ∈ baseW9Gap4.evalSet w9Gap4S w)) = true := by
  decide

theorem triple_9_5_1_lower :
    ∃ (M : Semiautomaton (Fin 9) Bool) (S A : Finset (Fin 9)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = 5 ∧ A.card = 1 ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 8 → ¬ M.AvoidsOrCompresses S A w := by
  refine ⟨baseW9Gap4, w9Gap4S, w9Gap4A, baseW9Gap4_stronglyConnected, baseW9Gap4_synchronizing,
    by decide, by decide, by decide, by decide, ?_⟩
  intro w hw hav
  have hb := (allWordsBelow_iff 8 _).mp baseW9Gap4_lower_dec w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  rcases hav with h1 | h2
  · apply h1
    intro x hx
    have hx8 : x = ⟨8, by decide⟩ := Finset.mem_singleton.mp hx
    subst hx8; exact hb.2
  · omega

/-! ## Corank-3 Main Theorems and Upgraded Complete Classifications (`n ≤ 8` and `n ≤ 9`) -/

/-- **Corank-3 Exact Universal Theorem (`4 ≤ n - a ≤ 9`)**:
For all `n ≥ 5` and `1 ≤ a ≤ n - 4` with `n - a ≤ 9`,
`f_{sc,2}(n, n - 3, a) = f_{sync}(n, n - 3, a) = f_{gen}(n, n - 3, a) = n - a`. -/
theorem theorem_corank_three_exact_le_nine {n a : ℕ}
    (hn : 5 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 4) (hna9 : n - a ≤ 9) :
    IsTightUniversalAvoidCompressThreshold n (n - 3) a (n - a) := by
  apply universal_of_tight_subspace
  by_cases hd4 : n - a = 4
  · have hs : n - 3 = a + 1 := by omega
    rw [hs]
    exact theorem4_gap_one_exact (by omega) ha1 (by omega)
  · by_cases hd5 : n - a = 5
    · have hs : n - 3 = a + 2 := by omega
      rw [hs]
      exact theorem4_gap_two_exact (by omega) ha1 (by omega)
    · by_cases hd6 : n - a = 6
      · have hs : n - 3 = a + 3 := by omega
        rw [hs]
        exact theorem4_gap_three_exact (by omega) ha1 (by omega)
      · have hup : ∀ (Sigma : Type) (M : Semiautomaton (Fin n) Sigma), M.IsSynchronizing →
            ∀ S A : Finset (Fin n), S.card = n - 3 → A.card = a → A.Nonempty → A ⊂ S →
              ∃ w : List Sigma, w.length ≤ n - a ∧ M.AvoidsOrCompresses S A w := by
          intro Sigma M hsy S A _ hAc hAne hAS
          rcases M.sync_avoid_or_compress_subspace_bound hsy hAne hAS with ⟨w, hlen, hw⟩
          rw [Fintype.card_fin, hAc] at hlen
          exact ⟨w, hlen, hw⟩
        by_cases hd7 : n - a = 7
        · rcases w8Spliced_corank_three_lower (n := n) (a := a) (by omega) ha1 (by omega)
            with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
          rcases hup Bool M hsy S A hSc hAc hAne hAS with ⟨w, hw_le, hw_av⟩
          have hw_eq : w.length = n - a := by
            by_contra hne
            exact hno w (by omega) hw_av
          exact ⟨hup, ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS,
            fun u hu => hno u (by omega), ⟨w, hw_eq, hw_av⟩⟩⟩
        · by_cases hd8 : n - a = 8
          · rcases w9Spliced_corank_three_lower (n := n) (a := a) (by omega) ha1 (by omega)
              with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
            rcases hup Bool M hsy S A hSc hAc hAne hAS with ⟨w, hw_le, hw_av⟩
            have hw_eq : w.length = n - a := by
              by_contra hne
              exact hno w (by omega) hw_av
            exact ⟨hup, ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS,
              fun u hu => hno u (by omega), ⟨w, hw_eq, hw_av⟩⟩⟩
          · have hd9 : n - a = 9 := by omega
            rcases w10Spliced_corank_three_lower (n := n) (a := a) (by omega) ha1 (by omega)
              with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
            rcases hup Bool M hsy S A hSc hAc hAne hAS with ⟨w, hw_le, hw_av⟩
            have hw_eq : w.length = n - a := by
              by_contra hne
              exact hno w (by omega) hw_av
            exact ⟨hup, ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS,
              fun u hu => hno u (by omega), ⟨w, hw_eq, hw_av⟩⟩⟩

/-- **Corank-3 Two-Sided Asymptotic Theorem (`n - a ≥ 10`, i.e., `n ≥ 11` and `1 ≤ a ≤ n - 10`)**:
Every synchronizing `n`-state automaton admits an avoid-or-compress word of length `≤ 10`, while
`w10Spliced n` provides an explicit binary strongly connected synchronizing `n`-state witness
requiring length `≥ 9` (`9 ≤ f_{sc,2}(n, n - 3, a) ≤ f_{sync}(n, n - 3, a) ≤ 10`). -/
theorem theorem_corank_three_bounds_ge_ten {n a : ℕ}
    (hn : 11 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 10) :
    (∀ (Sigma : Type) (M : Semiautomaton (Fin n) Sigma), M.IsSynchronizing →
      ∀ S A : Finset (Fin n), S.card = n - 3 → A.card = a → A.Nonempty → A ⊂ S →
        ∃ w : List Sigma, w.length ≤ 10 ∧ M.AvoidsOrCompresses S A w) ∧
    (∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n - 3 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 9 → ¬ M.AvoidsOrCompresses S A w) := by
  refine ⟨?_, w10Spliced_corank_three_lower (by omega) ha1 (by omega)⟩
  intro Sigma M hsy S A hSc hAc hAne hAS
  rcases M.sync_avoid_or_compress_combined_bound hsy hAne hAS with ⟨w, hlen, hw⟩
  rw [Fintype.card_fin, hSc, hAc] at hlen
  have hk : n - (n - 3) + 2 = 5 := by omega
  rw [hk, show Nat.choose 5 2 = 10 by decide] at hlen
  exact ⟨w, hlen.trans (Nat.min_le_right _ _), hw⟩

/-- **Complete Exact Classification for All `2 ≤ n ≤ 9` (All `120` Parameter Triples)**:
For every `2 ≤ n ≤ 9` and every `1 ≤ a < s ≤ n`,
`f_{sc,2}(n, s, a) = f_{sync}(n, s, a) = min (n - a) (Nat.choose (n - s + 2) 2)`. -/
theorem theorem5_complete_classification_le_nine {n s a : ℕ}
    (hn2 : 2 ≤ n) (hn9 : n ≤ 9) (ha1 : 1 ≤ a) (has : a < s) (hsn : s ≤ n) :
    IsTightAvoidCompressThreshold n s a (min (n - a) (Nat.choose (n - s + 2) 2)) := by
  by_cases hn7 : n ≤ 7
  · exact theorem5_complete_classification_le_seven hn2 hn7 ha1 has hsn
  · by_cases hc0 : s = n
    · rw [hc0, Nat.sub_self, show Nat.choose 2 2 = 1 by decide]
      have hmin : min (n - a) 1 = 1 := by omega
      rw [hmin]
      exact theorem2_corank_zero_exact hn2 ha1 (hc0 ▸ has)
    · by_cases hc1 : s = n - 1
      · rw [hc1]
        have hk : n - (n - 1) + 2 = 3 := by omega
        rw [hk, show Nat.choose 3 2 = 3 by decide]
        exact theorem2_corank_one_exact (by omega) ha1 (by omega)
      · by_cases hc2 : s = n - 2
        · rw [hc2]
          have hk : n - (n - 2) + 2 = 4 := by omega
          rw [hk, show Nat.choose 4 2 = 6 by decide]
          exact theorem3_corank_two_exact (by omega) ha1 (by omega)
        · by_cases hc3 : s = n - 3
          · rw [hc3]
            have hk : n - (n - 3) + 2 = 5 := by omega
            rw [hk, show Nat.choose 5 2 = 10 by decide]
            have hmin : min (n - a) 10 = n - a := by omega
            rw [hmin]
            exact (theorem_corank_three_exact_le_nine (by omega) ha1 (by omega) (by omega)).2
          · -- Remaining corank ≥ 4 with `8 ≤ n ≤ 9`: either gap `s - a ∈ {1, 2, 3}` or `(9, 5, 1)`!
            have hns4 : 4 ≤ n - s := by omega
            have hchoose_ge : 15 ≤ Nat.choose (n - s + 2) 2 := by
              have hmono : Nat.choose 6 2 ≤ Nat.choose (n - s + 2) 2 :=
                Nat.choose_le_choose 2 (by omega)
              have hc6 : Nat.choose 6 2 = 15 := by decide
              omega
            have hmin : min (n - a) (Nat.choose (n - s + 2) 2) = n - a := by omega
            rw [hmin]
            by_cases hd1 : s = a + 1
            · rw [hd1]
              exact theorem4_gap_one_exact (by omega) ha1 (by omega)
            · by_cases hd2 : s = a + 2
              · rw [hd2]
                exact theorem4_gap_two_exact (by omega) ha1 (by omega)
              · by_cases hd3 : s = a + 3
                · rw [hd3]
                  exact theorem4_gap_three_exact (by omega) ha1 (by omega)
                · -- Unique remaining triple for `n ≤ 9`: `(n, s, a) = (9, 5, 1)`!
                  have hn_eq : n = 9 := by omega
                  have hs_eq : s = 5 := by omega
                  have ha_eq : a = 1 := by omega
                  subst hn_eq; subst hs_eq; subst ha_eq
                  have hup : ∀ (Sigma : Type) (M : Semiautomaton (Fin 9) Sigma), M.IsSynchronizing →
                      ∀ S A : Finset (Fin 9), S.card = 5 → A.card = 1 → A.Nonempty → A ⊂ S →
                        ∃ w : List Sigma, w.length ≤ 8 ∧ M.AvoidsOrCompresses S A w := by
                    intro Sigma M hsy S A _ hAc hAne hAS
                    rcases M.sync_avoid_or_compress_subspace_bound hsy hAne hAS with ⟨w, hlen, hw⟩
                    rw [Fintype.card_fin, hAc] at hlen
                    exact ⟨w, hlen, hw⟩
                  rcases triple_9_5_1_lower with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
                  rcases hup Bool M hsy S A hSc hAc hAne hAS with ⟨w, hw_le, hw_av⟩
                  have hw_eq : w.length = 8 := by
                    by_contra hne
                    exact hno w (lt_of_le_of_ne hw_le hne) hw_av
                  exact ⟨hup, ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno, ⟨w, hw_eq, hw_av⟩⟩⟩

/-- **Complete Exact Classification for All `2 ≤ n ≤ 8` (All `84` Parameter Triples)**: -/
theorem theorem5_complete_classification_le_eight {n s a : ℕ}
    (hn2 : 2 ≤ n) (hn8 : n ≤ 8) (ha1 : 1 ≤ a) (has : a < s) (hsn : s ≤ n) :
    IsTightAvoidCompressThreshold n s a (min (n - a) (Nat.choose (n - s + 2) 2)) :=
  theorem5_complete_classification_le_nine hn2 (by omega) ha1 has hsn

end AvoidCompress

end
