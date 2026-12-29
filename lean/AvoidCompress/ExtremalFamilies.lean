module

public import AvoidCompress.HighCorank
public import Mathlib.Data.Finset.Interval

@[expose] public section

/-!
# Explicit Binary Strongly Connected Synchronizing Extremal Families

We construct explicit parametric families of 2-letter (`Bool`) strongly connected
synchronizing `n`-state semiautomata on `Fin n` and prove their exact avoid-or-compress lower
bounds:
1. **`cernyAut n`**: Černý's binary automaton $\mathscr{C}_n$, establishing sharpness of Corank 0
   (`= 1`) and Corank 1 (`= min (n - a) 3`) across all `n` and `a` (completing Theorem 2).
2. **`szykulaFig2Aut n` and `cycleLatchAut n a`**: The Cycle-Latch family $\mathscr{E}_{n, a}$,
   proving sharpness of `n - a` for `s = a + 1` across ALL `n ≥ 3` and `1 ≤ a ≤ n - 2`
   (Theorem 4(i)).
-/

namespace AvoidCompress

/-! ## Interval Subsets of `Fin n` -/

/-- Interval `{q : Fin n | lo ≤ q.1 ∧ q.1 < hi}` with cardinality `hi - lo` when `lo ≤ hi ≤ n`. -/
def finIco (n lo hi : ℕ) (hhi : hi ≤ n) : Finset (Fin n) :=
  (Finset.Ico lo hi).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hhi⟩)

@[simp]
theorem mem_finIco {n lo hi : ℕ} {hhi : hi ≤ n} {q : Fin n} :
    q ∈ finIco n lo hi hhi ↔ lo ≤ q.1 ∧ q.1 < hi := by
  simp only [finIco, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Ico, Fin.ext_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hq
    exact ⟨q.1, hq, rfl⟩

theorem card_finIco {n lo hi : ℕ} (_hlo : lo ≤ hi) (hhi : hi ≤ n) :
    (finIco n lo hi hhi).card = hi - lo := by
  unfold finIco
  have hinj : Function.Injective
      (fun x : {x // x ∈ Finset.Ico lo hi} =>
        (⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hhi⟩ : Fin n)) := by
    intro x y h
    exact Subtype.ext (Fin.mk.inj h)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Nat.card_Ico]

theorem nonempty_finIco {n lo hi : ℕ} (h : lo < hi) (hhi : hi ≤ n) :
    (finIco n lo hi hhi).Nonempty := by
  rw [← Finset.card_pos, card_finIco (Nat.le_of_lt h) hhi]
  omega

/-! ## Family 1: Černý's Binary Automaton $\mathscr{C}_n$ -/

/-- Černý's binary `n`-state semiautomaton (`false` = cyclic shift `+1 mod n`,
`true` = elementary collapse `0 ↦ 1`, fixing `1..n-1`). -/
def cernyAut (n : ℕ) (hn : 2 ≤ n) : Semiautomaton (Fin n) Bool where
  step i b :=
    match b with
    | false => ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    | true  => ⟨if i.1 = 0 then 1 else i.1, by split_ifs <;> omega⟩

@[simp]
theorem cernyAut_step_false_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((cernyAut n hn).step i false).1 = (i.1 + 1) % n := rfl

@[simp]
theorem cernyAut_step_true_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((cernyAut n hn).step i true).1 = if i.1 = 0 then 1 else i.1 := rfl

theorem cernyAut_eval_replicate_false_val {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (i : Fin n) :
    ((cernyAut n hn).eval i (List.replicate t false)).1 = (i.1 + t) % n := by
  induction t with
  | zero =>
      simp [Nat.mod_eq_of_lt i.2]
  | succ t ih =>
      rw [Semiautomaton.eval_replicate_succ', cernyAut_step_false_val, ih,
        Nat.mod_add_mod, Nat.add_assoc]

theorem cernyAut_stronglyConnected {n : ℕ} (hn : 2 ≤ n) :
    (cernyAut n hn).IsStronglyConnected := by
  intro p q
  refine ⟨List.replicate (q.1 + n - p.1) false, Fin.ext ?_⟩
  rw [cernyAut_eval_replicate_false_val]
  have hp : p.1 ≤ n := Nat.le_of_lt p.2
  have hsum : p.1 + (q.1 + n - p.1) = q.1 + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]

theorem cernyAut_synchronizing {n : ℕ} (hn : 2 ≤ n) :
    (cernyAut n hn).IsSynchronizing := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Semiautomaton.isSynchronizing_iff_pairsSynchronizable]
  have hdist : ∀ d : ℕ, d < n → ∀ p q : Fin n, (q.1 + n - p.1) % n = d →
      ∃ w : List Bool, (cernyAut n hn).eval p w = (cernyAut n hn).eval q w := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro hd p q hpq
        by_cases hd0 : d = 0
        · subst hd0
          have hpqe : p = q := by
            apply Fin.ext
            by_cases hqp : p.1 ≤ q.1
            · have hEq : q.1 + n - p.1 = (q.1 - p.1) + n := by omega
              rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hpq
              omega
            · have hlt : q.1 + n - p.1 < n := by omega
              rw [Nat.mod_eq_of_lt hlt] at hpq
              omega
          exact ⟨[], by simp [hpqe]⟩
        · let w₁ := List.replicate (n - p.1) false
          have hp1 : ((cernyAut n hn).eval p w₁).1 = 0 := by
            rw [cernyAut_eval_replicate_false_val, show p.1 + (n - p.1) = n by omega, Nat.mod_self]
          have hq1 : ((cernyAut n hn).eval q w₁).1 = d := by
            rw [cernyAut_eval_replicate_false_val, show q.1 + (n - p.1) = q.1 + n - p.1 by omega,
              hpq]
          have hp2 : (cernyAut n hn).eval p (w₁ ++ [true]) = ⟨1, by omega⟩ := by
            apply Fin.ext
            rw [Semiautomaton.eval_append, Semiautomaton.eval_singleton, cernyAut_step_true_val,
              hp1]
            simp
          have hq2 : (cernyAut n hn).eval q (w₁ ++ [true]) = ⟨d, hd⟩ := by
            apply Fin.ext
            rw [Semiautomaton.eval_append, Semiautomaton.eval_singleton, cernyAut_step_true_val,
              hq1]
            simp [hd0]
          by_cases hd1 : d = 1
          · refine ⟨w₁ ++ [true], ?_⟩
            rw [hp2, hq2]
            exact Fin.ext (by dsimp; omega)
          · have hmod : (d + n - 1) % n = d - 1 := by
              rw [show d + n - 1 = (d - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rcases ih (d - 1) (by omega) (by omega) ⟨1, by omega⟩ ⟨d, hd⟩ hmod with ⟨w₂, hw₂⟩
            refine ⟨(w₁ ++ [true]) ++ w₂, ?_⟩
            rw [Semiautomaton.eval_append _ p (w₁ ++ [true]) w₂,
              Semiautomaton.eval_append _ q (w₁ ++ [true]) w₂, hp2, hq2, hw₂]
  intro p q
  exact hdist ((q.1 + n - p.1) % n) (Nat.mod_lt _ (by omega)) p q rfl

/-- **Corank 0 Lower Bound (`= 1`)** on `cernyAut n`. -/
theorem cernyAut_corank_zero_lower {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 1 → ¬ M.AvoidsOrCompresses S A w := by
  have han_le : a ≤ n := Nat.le_of_lt han
  let S : Finset (Fin n) := Finset.univ
  let A : Finset (Fin n) := finIco n 0 a han_le
  refine ⟨cernyAut n hn, S, A, cernyAut_stronglyConnected hn, cernyAut_synchronizing hn,
    by simp [S], card_finIco (Nat.zero_le a) han_le |>.trans (Nat.sub_zero a),
    nonempty_finIco (by omega) han_le, ?_, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ A, ?_⟩
    intro heq
    have hc := congr_arg Finset.card heq
    rw [card_finIco (Nat.zero_le a) han_le, Finset.card_univ, Fintype.card_fin] at hc
    omega
  · intro w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold Semiautomaton.AvoidsOrCompresses
    simp [S, Finset.subset_univ]

private theorem mem_univ_erase_iff_val {n k : ℕ} (hk : k < n) (q : Fin n) :
    q ∈ (Finset.univ : Finset (Fin n)).erase ⟨k, hk⟩ ↔ q.1 ≠ k := by
  simp [Fin.ext_iff]

private theorem cernyAut_step_erase_zero {n : ℕ} (hn : 3 ≤ n) :
    (cernyAut n (by omega)).evalSet (Finset.univ.erase ⟨0, by omega⟩) [false] =
      Finset.univ.erase ⟨1, by omega⟩ ∧
    (cernyAut n (by omega)).evalSet (Finset.univ.erase ⟨0, by omega⟩) [true] =
      Finset.univ.erase ⟨0, by omega⟩ := by
  constructor
  · ext x
    rw [Semiautomaton.mem_evalSet, mem_univ_erase_iff_val]
    simp only [Semiautomaton.eval_singleton, mem_univ_erase_iff_val]
    constructor
    · rintro ⟨q, hq0, rfl⟩
      rw [cernyAut_step_false_val]
      have hq_lt : q.1 < n := q.2
      by_cases hlast : q.1 + 1 = n
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro hx1
      by_cases hx0 : x.1 = 0
      · refine ⟨⟨n - 1, by omega⟩, ?_, Fin.ext ?_⟩
        · dsimp; omega
        · rw [cernyAut_step_false_val]; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self, hx0]
      · refine ⟨⟨x.1 - 1, by omega⟩, ?_, Fin.ext ?_⟩
        · dsimp; omega
        · rw [cernyAut_step_false_val]; dsimp
          rw [show x.1 - 1 + 1 = x.1 by omega, Nat.mod_eq_of_lt x.2]
  · ext x
    rw [Semiautomaton.mem_evalSet, mem_univ_erase_iff_val]
    simp only [Semiautomaton.eval_singleton, mem_univ_erase_iff_val]
    constructor
    · rintro ⟨q, hq0, rfl⟩
      rw [cernyAut_step_true_val]
      simp [hq0]
    · intro hx0
      refine ⟨x, hx0, Fin.ext ?_⟩
      rw [cernyAut_step_true_val]
      simp [hx0]

private theorem cernyAut_step_erase_one {n : ℕ} (hn : 4 ≤ n) :
    (cernyAut n (by omega)).evalSet (Finset.univ.erase ⟨1, by omega⟩) [false] =
      Finset.univ.erase ⟨2, by omega⟩ ∧
    (cernyAut n (by omega)).evalSet (Finset.univ.erase ⟨1, by omega⟩) [true] =
      Finset.univ.erase ⟨0, by omega⟩ := by
  constructor
  · ext x
    rw [Semiautomaton.mem_evalSet, mem_univ_erase_iff_val]
    simp only [Semiautomaton.eval_singleton, mem_univ_erase_iff_val]
    constructor
    · rintro ⟨q, hq1, rfl⟩
      rw [cernyAut_step_false_val]
      have hq_lt : q.1 < n := q.2
      by_cases hlast : q.1 + 1 = n
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro hx2
      by_cases hx0 : x.1 = 0
      · refine ⟨⟨n - 1, by omega⟩, ?_, Fin.ext ?_⟩
        · dsimp; omega
        · rw [cernyAut_step_false_val]; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self, hx0]
      · refine ⟨⟨x.1 - 1, by omega⟩, ?_, Fin.ext ?_⟩
        · dsimp; omega
        · rw [cernyAut_step_false_val]; dsimp
          rw [show x.1 - 1 + 1 = x.1 by omega, Nat.mod_eq_of_lt x.2]
  · ext x
    rw [Semiautomaton.mem_evalSet, mem_univ_erase_iff_val]
    simp only [Semiautomaton.eval_singleton, mem_univ_erase_iff_val]
    constructor
    · rintro ⟨q, hq1, rfl⟩
      rw [cernyAut_step_true_val]
      split_ifs <;> omega
    · intro hx0
      by_cases hx1 : x.1 = 1
      · refine ⟨⟨0, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
        rw [cernyAut_step_true_val]; dsimp; omega
      · refine ⟨x, hx1, Fin.ext ?_⟩
        rw [cernyAut_step_true_val]; simp [hx0]

/-- **Corank 1 Lower Bound (`= min (n - a) 3`)** on `cernyAut n`. -/
theorem cernyAut_corank_one_lower {n a : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 2) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n - 1 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < min (n - a) 3 → ¬ M.AvoidsOrCompresses S A w := by
  let M := cernyAut n (by omega)
  let S : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
  have hScard : S.card = n - 1 := by
    simp [S, Finset.card_erase_of_mem]
  have herase_card : ∀ k : ℕ, (hk : k < n) →
      ((Finset.univ : Finset (Fin n)).erase ⟨k, hk⟩).card = n - 1 := by
    intro k _
    simp [Finset.card_erase_of_mem]
  by_cases ha_top : a = n - 2
  · have hmin : min (n - a) 3 = 2 := by omega
    let A : Finset (Fin n) := finIco n 2 n (le_refl n)
    have hAcard : A.card = a := by
      rw [card_finIco (by omega) (le_refl n)]
      omega
    have hA_in : ∀ k : ℕ, (hk : k < 2) →
        A ⊆ (Finset.univ : Finset (Fin n)).erase ⟨k, by omega⟩ := by
      intro k hk q hq
      rw [mem_finIco] at hq
      rw [mem_univ_erase_iff_val]
      omega
    have hAS : A ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hA_in 0 (by omega), ?_⟩
      intro heq
      have hc := congr_arg Finset.card heq
      omega
    refine ⟨M, S, A, cernyAut_stronglyConnected (by omega), cernyAut_synchronizing (by omega),
      hScard, hAcard, nonempty_finIco (by omega) (le_refl n), hAS, ?_⟩
    rw [hmin]
    rcases cernyAut_step_erase_zero hn with ⟨hf0, ht0⟩
    intro w hw hav
    unfold Semiautomaton.AvoidsOrCompresses at hav
    cases w with
    | nil =>
        rw [Semiautomaton.evalSet_nil] at hav
        rcases hav with h1 | h2
        · exact h1 (hA_in 0 (by omega))
        · omega
    | cons b rest =>
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
        subst hrest
        cases b
        · rw [hf0] at hav
          rcases hav with h1 | h2
          · exact h1 (hA_in 1 (by omega))
          · dsimp [S] at h2
            rw [herase_card 1 (by omega), herase_card 0 (by omega)] at h2; omega
        · rw [ht0] at hav
          rcases hav with h1 | h2
          · exact h1 (hA_in 0 (by omega))
          · dsimp [S] at h2; omega
  · have ha_le3 : a ≤ n - 3 := by omega
    have hn4 : 4 ≤ n := by omega
    have hmin : min (n - a) 3 = 3 := by omega
    have hhi : a + 3 ≤ n := by omega
    let A : Finset (Fin n) := finIco n 3 (a + 3) hhi
    have hAcard : A.card = a := by
      rw [card_finIco (by omega) hhi]
      omega
    have hA_in : ∀ k : ℕ, (hk : k < 3) →
        A ⊆ (Finset.univ : Finset (Fin n)).erase ⟨k, by omega⟩ := by
      intro k hk q hq
      rw [mem_finIco] at hq
      rw [mem_univ_erase_iff_val]
      omega
    have hAS : A ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hA_in 0 (by omega), ?_⟩
      intro heq
      have hc := congr_arg Finset.card heq
      omega
    refine ⟨M, S, A, cernyAut_stronglyConnected (by omega), cernyAut_synchronizing (by omega),
      hScard, hAcard, nonempty_finIco (by omega) hhi, hAS, ?_⟩
    rw [hmin]
    rcases cernyAut_step_erase_zero hn with ⟨hf0, ht0⟩
    rcases cernyAut_step_erase_one hn4 with ⟨hf1, ht1⟩
    have hreach : ∀ w : List Bool, w.length ≤ 2 →
        M.evalSet S w = Finset.univ.erase ⟨0, by omega⟩ ∨
        M.evalSet S w = Finset.univ.erase ⟨1, by omega⟩ ∨
        M.evalSet S w = Finset.univ.erase ⟨2, by omega⟩ := by
      intro w hw
      cases w with
      | nil => left; simp [S]
      | cons b₁ r₁ =>
          cases r₁ with
          | nil =>
              cases b₁
              · right; left; exact hf0
              · left; exact ht0
          | cons b₂ r₂ =>
              have hr₂ : r₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
              subst hr₂
              have hcat : ([b₁, b₂] : List Bool) = [b₁] ++ [b₂] := rfl
              rw [hcat, Semiautomaton.evalSet_append]
              cases b₁ <;> cases b₂
              · rw [hf0, hf1]; right; right; rfl
              · rw [hf0, ht1]; left; rfl
              · rw [ht0, hf0]; right; left; rfl
              · rw [ht0, ht0]; left; rfl
    intro w hw hav
    unfold Semiautomaton.AvoidsOrCompresses at hav
    rcases hreach w (by omega) with h0 | h1 | h2
    · rw [h0] at hav
      rcases hav with ha_not | hc_lt
      · exact ha_not (hA_in 0 (by omega))
      · dsimp [S] at hc_lt; omega
    · rw [h1] at hav
      rcases hav with ha_not | hc_lt
      · exact ha_not (hA_in 1 (by omega))
      · dsimp [S] at hc_lt
        rw [herase_card 1 (by omega), herase_card 0 (by omega)] at hc_lt; omega
    · rw [h2] at hav
      rcases hav with ha_not | hc_lt
      · exact ha_not (hA_in 2 (by omega))
      · dsimp [S] at hc_lt
        rw [herase_card 2 (by omega), herase_card 0 (by omega)] at hc_lt; omega

/-! ## Family 2: Szykuła's Figure 2 (`a = 1, s = 2`) and Cycle-Latch Automaton (`s = a + 1`) -/

/-- Szykuła's Figure 2 binary automaton (`s = 2, a = 1`, achieving `n - 1` for all `n ≥ 2`). -/
def szykulaFig2Aut (n : ℕ) (hn : 2 ≤ n) : Semiautomaton (Fin n) Bool where
  step i b :=
    match b with
    | false => ⟨if i.1 + 1 < n then i.1 + 1 else n - 1, by split_ifs <;> omega⟩
    | true  => ⟨if i.1 = n - 1 then 0 else n - 1, by split_ifs <;> omega⟩

@[simp]
theorem szykulaFig2Aut_step_false_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((szykulaFig2Aut n hn).step i false).1 = if i.1 + 1 < n then i.1 + 1 else n - 1 := rfl

@[simp]
theorem szykulaFig2Aut_step_true_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((szykulaFig2Aut n hn).step i true).1 = if i.1 = n - 1 then 0 else n - 1 := rfl

theorem szykulaFig2Aut_eval_rep_false_val {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (i : Fin n) :
    ((szykulaFig2Aut n hn).eval i (List.replicate t false)).1 = min (i.1 + t) (n - 1) := by
  induction t with
  | zero =>
      simp only [List.replicate_zero, Semiautomaton.eval_nil, Nat.add_zero]
      have hi : i.1 < n := i.2
      omega
  | succ t ih =>
      rw [Semiautomaton.eval_replicate_succ', szykulaFig2Aut_step_false_val, ih]
      split_ifs <;> omega

theorem szykulaFig2Aut_synchronizing {n : ℕ} (hn : 2 ≤ n) :
    (szykulaFig2Aut n hn).IsSynchronizing := by
  refine ⟨List.replicate (n - 1) false, ?_⟩
  have hsub : (szykulaFig2Aut n hn).evalSet Finset.univ (List.replicate (n - 1) false) ⊆
      {⟨n - 1, by omega⟩} := by
    intro x hx
    rcases Semiautomaton.mem_evalSet _ _ _ _ |>.mp hx with ⟨q, _, rfl⟩
    rw [Finset.mem_singleton]
    apply Fin.ext
    rw [szykulaFig2Aut_eval_rep_false_val]
    dsimp
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

theorem szykulaFig2Aut_stronglyConnected {n : ℕ} (hn : 2 ≤ n) :
    (szykulaFig2Aut n hn).IsStronglyConnected := by
  intro p q
  refine ⟨(List.replicate (n - 1) false ++ [true]) ++ List.replicate q.1 false, Fin.ext ?_⟩
  rw [Semiautomaton.eval_append, szykulaFig2Aut_eval_rep_false_val,
    Semiautomaton.eval_append, Semiautomaton.eval_singleton, szykulaFig2Aut_step_true_val,
    szykulaFig2Aut_eval_rep_false_val]
  have h1 : min (p.1 + (n - 1)) (n - 1) = n - 1 := by omega
  rw [h1]
  simp only [↓reduceIte, Nat.zero_add]
  have hq : q.1 < n := q.2
  omega

theorem szykulaFig2Aut_lower {n : ℕ} (hn : 3 ≤ n) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = 2 ∧ A.card = 1 ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < n - 1 → ¬ M.AvoidsOrCompresses S A w := by
  let M := szykulaFig2Aut n (by omega)
  let top : Fin n := ⟨n - 1, by omega⟩
  let pairAt : (j : ℕ) → j < n - 1 → Finset (Fin n) := fun j hj =>
    {⟨j, by omega⟩, top}
  let A : Finset (Fin n) := {top}
  let S : Finset (Fin n) := pairAt 0 (by omega)
  have hpair_card : ∀ (j : ℕ) (hj : j < n - 1), (pairAt j hj).card = 2 := by
    intro j hj
    dsimp [pairAt]
    rw [Finset.card_pair]
    intro heq
    have hv : j = n - 1 := Fin.mk.inj heq
    omega
  have hA_sub : ∀ (j : ℕ) (hj : j < n - 1), A ⊆ pairAt j hj := by
    intro j hj x hx
    rw [Finset.mem_singleton.mp hx]
    dsimp [pairAt]
    simp
  have hAS : A ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hA_sub 0 (by omega), ?_⟩
    intro heq
    have hc := congr_arg Finset.card heq
    have hSc : S.card = 2 := hpair_card 0 (by omega)
    have hAc : A.card = 1 := Finset.card_singleton top
    omega
  refine ⟨M, S, A, szykulaFig2Aut_stronglyConnected (by omega),
    szykulaFig2Aut_synchronizing (by omega), hpair_card 0 (by omega), Finset.card_singleton top,
    Finset.singleton_nonempty top, hAS, ?_⟩
  have hreach : ∀ w : List Bool, w.length ≤ n - 2 →
      ∃ (j : ℕ) (hj : j < n - 1), j ≤ w.length ∧ M.evalSet S w = pairAt j hj := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        intro _
        exact ⟨0, by omega, le_refl 0, by simp [S]⟩
    | append_singleton u b ih =>
        intro hlen
        simp only [List.length_append, List.length_singleton] at hlen
        rcases ih (by omega) with ⟨j, hj, hj_le, hEq⟩
        rw [Semiautomaton.evalSet_append, hEq]
        cases b
        · refine ⟨j + 1, by omega, by simp; omega, ?_⟩
          ext x
          simp only [pairAt, Semiautomaton.mem_evalSet, Semiautomaton.eval_singleton,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨q, rfl | rfl, rfl⟩
            · left; apply Fin.ext; rw [szykulaFig2Aut_step_false_val]; dsimp; split_ifs <;> omega
            · right; apply Fin.ext; rw [szykulaFig2Aut_step_false_val]; dsimp [top]
              split_ifs <;> omega
          · rintro (rfl | rfl)
            · refine ⟨⟨j, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
              rw [szykulaFig2Aut_step_false_val]; dsimp; split_ifs <;> omega
            · refine ⟨top, Or.inr rfl, Fin.ext ?_⟩
              rw [szykulaFig2Aut_step_false_val]; dsimp [top]; split_ifs <;> omega
        · refine ⟨0, by omega, by simp, ?_⟩
          ext x
          simp only [pairAt, Semiautomaton.mem_evalSet, Semiautomaton.eval_singleton,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨q, rfl | rfl, rfl⟩
            · right; apply Fin.ext; rw [szykulaFig2Aut_step_true_val]; dsimp [top]
              split_ifs <;> omega
            · left; apply Fin.ext; rw [szykulaFig2Aut_step_true_val]; dsimp [top]
              split_ifs <;> omega
          · rintro (rfl | rfl)
            · refine ⟨top, Or.inr rfl, Fin.ext ?_⟩
              rw [szykulaFig2Aut_step_true_val]; dsimp [top]; split_ifs <;> omega
            · refine ⟨⟨j, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
              rw [szykulaFig2Aut_step_true_val]; dsimp [top]; split_ifs <;> omega
  intro w hw hav
  rcases hreach w (by omega) with ⟨j, hj, _, hEq⟩
  unfold Semiautomaton.AvoidsOrCompresses at hav
  rw [hEq] at hav
  rcases hav with h1 | h2
  · exact h1 (hA_sub j hj)
  · rw [hpair_card j hj, hpair_card 0 (by omega)] at h2
    omega

/-- Cycle-Latch binary automaton $\mathscr{E}_{n, a}$ for `a ≥ 2` and `m = n - a ≥ 3` (`s = a + 1`). -/
def cycleLatchAut (n a : ℕ) (ha : 2 ≤ a) (hm : 3 ≤ n - a) : Semiautomaton (Fin n) Bool where
  step i b :=
    match b with
    | false => ⟨if i.1 + 1 < n then i.1 + 1 else n - a, by split_ifs <;> omega⟩
    | true  =>
        ⟨if i.1 + 2 ≤ n - a then n - a
         else if i.1 + 1 = n - a then n - a + 1
         else if i.1 = n - a then 0
         else i.1, by split_ifs <;> omega⟩

@[simp]
theorem cycleLatchAut_step_false_val {n a : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ n - a) (i : Fin n) :
    ((cycleLatchAut n a ha hm).step i false).1 =
      if i.1 + 1 < n then i.1 + 1 else n - a := rfl

@[simp]
theorem cycleLatchAut_step_true_val {n a : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ n - a) (i : Fin n) :
    ((cycleLatchAut n a ha hm).step i true).1 =
      if i.1 + 2 ≤ n - a then n - a
      else if i.1 + 1 = n - a then n - a + 1
      else if i.1 = n - a then 0
      else i.1 := rfl

theorem cycleLatchAut_eval_rep_false_low {n a : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ n - a)
    {i t : ℕ} (hit : i + t ≤ n - a) :
    ((cycleLatchAut n a ha hm).eval ⟨i, by omega⟩ (List.replicate t false)).1 = i + t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Semiautomaton.eval_replicate_succ', cycleLatchAut_step_false_val, ih (by omega)]
      split_ifs <;> omega

theorem cycleLatchAut_eval_rep_false_cycle {n a : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ n - a)
    (r t : ℕ) (hr : r < a) :
    ((cycleLatchAut n a ha hm).eval ⟨(n - a) + r, by omega⟩ (List.replicate t false)).1 =
      (n - a) + (r + t) % a := by
  induction t with
  | zero =>
      dsimp
      rw [Nat.mod_eq_of_lt hr]
  | succ t ih =>
      rw [Semiautomaton.eval_replicate_succ', cycleLatchAut_step_false_val, ih]
      have hlt_mod : (r + t) % a < a := Nat.mod_lt _ (by omega)
      by_cases hwrap : (r + t) % a + 1 = a
      · have hnot : ¬ ((n - a) + (r + t) % a + 1 < n) := by omega
        simp only [hnot, ↓reduceIte]
        have hmod0 : (r + (t + 1)) % a = 0 := by
          rw [← Nat.add_assoc, ← Nat.mod_add_mod, hwrap, Nat.mod_self]
        omega
      · have hyes : (n - a) + (r + t) % a + 1 < n := by omega
        simp only [hyes, ↓reduceIte]
        have hmod1 : (r + (t + 1)) % a = (r + t) % a + 1 := by
          rw [← Nat.add_assoc, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega

theorem cycleLatchAut_stronglyConnected {n a : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ n - a) :
    (cycleLatchAut n a ha hm).IsStronglyConnected := by
  let M := cycleLatchAut n a ha hm
  let m := n - a
  have h_to_A : ∀ p : Fin n, ∃ (r : ℕ) (_ : r < a) (w₁ : List Bool),
      M.eval p w₁ = ⟨m + r, by omega⟩ := by
    intro p
    by_cases hp : p.1 < m
    · refine ⟨0, by omega, List.replicate (m - p.1) false, Fin.ext ?_⟩
      have h := cycleLatchAut_eval_rep_false_low ha hm (i := p.1) (t := m - p.1) (by omega)
      simpa [M, m, show p.1 + (m - p.1) = m by omega] using h
    · refine ⟨p.1 - m, by omega, [], Fin.ext ?_⟩
      dsimp [m]; omega
  have h_A_to_m : ∀ (r : ℕ) (hr : r < a), ∃ w₂ : List Bool,
      M.eval ⟨m + r, by omega⟩ w₂ = ⟨m, by omega⟩ := by
    intro r hr
    refine ⟨List.replicate ((a - r) % a) false, Fin.ext ?_⟩
    have h := cycleLatchAut_eval_rep_false_cycle ha hm r ((a - r) % a) hr
    have h0 : (r + (a - r) % a) % a = 0 := by
      rw [Nat.add_mod_mod, show r + (a - r) = a by omega, Nat.mod_self]
    dsimp [M, m] at h ⊢
    omega
  have hm0 : M.step ⟨m, by omega⟩ true = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [cycleLatchAut_step_true_val]
    dsimp [m]
    split_ifs <;> omega
  have h_m_to_q : ∀ q : Fin n, ∃ w₃ : List Bool, M.eval ⟨m, by omega⟩ w₃ = q := by
    intro q
    by_cases hq : q.1 ≤ m
    · refine ⟨true :: List.replicate q.1 false, Fin.ext ?_⟩
      rw [Semiautomaton.eval_cons, hm0]
      have h := cycleLatchAut_eval_rep_false_low ha hm (i := 0) (t := q.1) (by omega)
      simpa [M] using h
    · refine ⟨(true :: List.replicate m false) ++ List.replicate (q.1 - m) false, Fin.ext ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_cons, hm0]
      have h1 : M.eval ⟨0, by omega⟩ (List.replicate m false) = ⟨m + 0, by omega⟩ := by
        apply Fin.ext
        have h := cycleLatchAut_eval_rep_false_low ha hm (i := 0) (t := m) (by omega)
        dsimp [M, m] at h ⊢
        omega
      rw [h1]
      have h2 := cycleLatchAut_eval_rep_false_cycle ha hm 0 (q.1 - m) (by omega)
      have hlt : q.1 - m < a := by omega
      rw [Nat.zero_add, Nat.mod_eq_of_lt hlt] at h2
      dsimp [M, m] at h2 ⊢
      omega
  intro p q
  rcases h_to_A p with ⟨r, hr, w₁, hw₁⟩
  rcases h_A_to_m r hr with ⟨w₂, hw₂⟩
  rcases h_m_to_q q with ⟨w₃, hw₃⟩
  refine ⟨(w₁ ++ w₂) ++ w₃, ?_⟩
  rw [Semiautomaton.eval_append, Semiautomaton.eval_append, hw₁, hw₂, hw₃]

theorem cycleLatchAut_synchronizing {n a : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ n - a) :
    (cycleLatchAut n a ha hm).IsSynchronizing := by
  let M := cycleLatchAut n a ha hm
  let m := n - a
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Semiautomaton.isSynchronizing_iff_pairsSynchronizable]
  have hinA : ∀ q : Fin n, m ≤ (M.eval q (List.replicate m false)).1 := by
    intro q
    by_cases hq : q.1 < m
    · have hsplit : List.replicate m false =
          List.replicate (m - q.1) false ++ List.replicate q.1 false := by
        rw [← List.replicate_add, show m - q.1 + q.1 = m by omega]
      rw [hsplit, Semiautomaton.eval_append]
      have h1 : M.eval q (List.replicate (m - q.1) false) = ⟨(n - a) + 0, by omega⟩ := by
        apply Fin.ext
        have h := cycleLatchAut_eval_rep_false_low ha hm (i := q.1) (t := m - q.1) (by omega)
        dsimp [M, m] at h ⊢
        omega
      rw [h1]
      have h2 := cycleLatchAut_eval_rep_false_cycle ha hm 0 q.1 (by omega)
      dsimp [M, m] at h2 ⊢
      omega
    · have hq' : q = ⟨(n - a) + (q.1 - m), by omega⟩ := by
        apply Fin.ext; dsimp [m]; omega
      rw [hq']
      have h2 := cycleLatchAut_eval_rep_false_cycle ha hm (q.1 - m) m (by omega)
      dsimp [M, m] at h2 ⊢
      omega
  have hm_bab : M.eval ⟨m, by omega⟩ [true, false, true] = ⟨m, by omega⟩ := by
    simp only [Semiautomaton.eval_cons, Semiautomaton.eval_nil]
    have s1 : M.step ⟨m, by omega⟩ true = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
    have s2 : M.step ⟨0, by omega⟩ false = ⟨1, by omega⟩ := by
      apply Fin.ext; rw [cycleLatchAut_step_false_val]; dsimp
      have h1n : 1 < n := by omega
      simp [h1n]
    have s3 : M.step ⟨1, by omega⟩ true = ⟨m, by omega⟩ := by
      apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]
      have h1m : 1 + 2 ≤ n - a := by omega
      simp [h1m]
    rw [s1, s2, s3]
  have hstep_inc : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r + 1 < a),
      M.eval ⟨(n - a) + r, by omega⟩ [true, false, true] = ⟨(n - a) + (r + 1), by omega⟩ := by
    intro r hr1 hra
    simp only [Semiautomaton.eval_cons, Semiautomaton.eval_nil]
    have s1 : M.step ⟨(n - a) + r, by omega⟩ true = ⟨(n - a) + r, by omega⟩ := by
      apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp; split_ifs <;> omega
    have s2 : M.step ⟨(n - a) + r, by omega⟩ false = ⟨(n - a) + (r + 1), by omega⟩ := by
      apply Fin.ext; rw [cycleLatchAut_step_false_val]; dsimp; split_ifs <;> omega
    have s3 : M.step ⟨(n - a) + (r + 1), by omega⟩ true = ⟨(n - a) + (r + 1), by omega⟩ := by
      apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp; split_ifs <;> omega
    rw [s1, s2, s3]
  have hreach_from_1 : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r < a),
      ∃ w : List Bool,
        M.eval ⟨n - a, by omega⟩ w = ⟨n - a, by omega⟩ ∧
        M.eval ⟨(n - a) + 1, by omega⟩ w = ⟨(n - a) + r, by omega⟩ := by
    intro r hr1
    induction r with
    | zero => intro _; omega
    | succ r ih =>
        intro hra
        by_cases hr0 : r = 0
        · subst hr0; exact ⟨[], rfl, rfl⟩
        · rcases ih (by omega) (by omega) with ⟨w, hw1, hw2⟩
          refine ⟨w ++ [true, false, true], ?_, ?_⟩
          · rw [Semiautomaton.eval_append, hw1, hm_bab]
          · rw [Semiautomaton.eval_append, hw2, hstep_inc r (by omega) hra]
  have hreach_to_last : ∀ (d : ℕ) (r : ℕ) (_ : 1 ≤ r) (_ : r < a), a - 1 - r = d →
      ∃ w : List Bool,
        M.eval ⟨n - a, by omega⟩ w = ⟨n - a, by omega⟩ ∧
        M.eval ⟨(n - a) + r, by omega⟩ w = ⟨(n - a) + (a - 1), by omega⟩ := by
    intro d
    induction d with
    | zero =>
        intro r hr1 hra hd
        have heq : r = a - 1 := by omega
        subst heq
        exact ⟨[], rfl, rfl⟩
    | succ d ih =>
        intro r hr1 hra hd
        rcases ih (r + 1) (by omega) (by omega) (by omega) with ⟨w, hw1, hw2⟩
        refine ⟨[true, false, true] ++ w, ?_, ?_⟩
        · rw [Semiautomaton.eval_append, hm_bab, hw1]
        · rw [Semiautomaton.eval_append, hstep_inc r hr1 (by omega), hw2]
  have hmerge_pair_m1_mp1 :
      M.step ⟨m - 1, by omega⟩ true = ⟨m + 1, by omega⟩ ∧
      M.step ⟨m + 1, by omega⟩ true = ⟨m + 1, by omega⟩ := by
    constructor
    · apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
    · apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
  have hmerge_last : ∃ w : List Bool,
      M.eval ⟨m, by omega⟩ w = M.eval ⟨m + (a - 1), by omega⟩ w := by
    let r_star := (a + 1 - (m - 1) % a) % a
    have hr_mod : (r_star + (m - 1)) % a = 1 := by
      have hlt : (m - 1) % a < a := Nat.mod_lt _ (by omega)
      dsimp [r_star]
      rw [Nat.mod_add_mod, ← Nat.add_mod_mod,
        show a + 1 - (m - 1) % a + (m - 1) % a = a + 1 by omega]
      rw [Nat.add_mod_left a 1, Nat.mod_eq_of_lt (by omega)]
    by_cases hr0 : r_star = 0
    · have hm1_mod : (m - 1) % a = 1 := by
        rw [hr0, Nat.zero_add] at hr_mod
        exact hr_mod
      refine ⟨([true, false, true] ++ List.replicate (m - 1) false) ++ [true], ?_⟩
      have hR1 : M.eval ⟨m + (a - 1), by omega⟩ [true, false, true] = ⟨0, by omega⟩ := by
        simp only [Semiautomaton.eval_cons, Semiautomaton.eval_nil]
        have s1 : M.step ⟨m + (a - 1), by omega⟩ true = ⟨m + (a - 1), by omega⟩ := by
          apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
        have s2 : M.step ⟨m + (a - 1), by omega⟩ false = ⟨m, by omega⟩ := by
          apply Fin.ext; rw [cycleLatchAut_step_false_val]; dsimp [m]; split_ifs <;> omega
        have s3 : M.step ⟨m, by omega⟩ true = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
        rw [s1, s2, s3]
      have hL2 : M.eval ⟨m, by omega⟩ (List.replicate (m - 1) false) = ⟨m + 1, by omega⟩ := by
        apply Fin.ext
        change ((cycleLatchAut n a ha hm).eval ⟨(n - a) + 0, by omega⟩
          (List.replicate (m - 1) false)).1 = (n - a) + 1
        rw [cycleLatchAut_eval_rep_false_cycle ha hm 0 (m - 1) (by omega), Nat.zero_add, hm1_mod]
      have hR2 : M.eval ⟨0, by omega⟩ (List.replicate (m - 1) false) = ⟨m - 1, by omega⟩ := by
        apply Fin.ext
        have h := cycleLatchAut_eval_rep_false_low ha hm (i := 0) (t := m - 1) (by omega)
        dsimp [M, m] at h ⊢
        omega
      rw [Semiautomaton.eval_append, Semiautomaton.eval_append, hm_bab, hL2,
        Semiautomaton.eval_append, Semiautomaton.eval_append, hR1, hR2,
        Semiautomaton.eval_singleton, Semiautomaton.eval_singleton,
        hmerge_pair_m1_mp1.2, hmerge_pair_m1_mp1.1]
    · have hr_lt : r_star < a := Nat.mod_lt _ (by omega)
      rcases hreach_from_1 r_star (by omega) hr_lt with ⟨w_mid, hmid1, hmid2⟩
      let u1 := [false] ++ w_mid
      have huL : M.eval ⟨m, by omega⟩ u1 = ⟨m + r_star, by omega⟩ := by
        rw [Semiautomaton.eval_append, Semiautomaton.eval_singleton]
        have hs : M.step ⟨m, by omega⟩ false = ⟨m + 1, by omega⟩ := by
          apply Fin.ext; rw [cycleLatchAut_step_false_val]; dsimp [m]; split_ifs <;> omega
        rw [hs, hmid2]
      have huR : M.eval ⟨m + (a - 1), by omega⟩ u1 = ⟨m, by omega⟩ := by
        rw [Semiautomaton.eval_append, Semiautomaton.eval_singleton]
        have hs : M.step ⟨m + (a - 1), by omega⟩ false = ⟨m, by omega⟩ := by
          apply Fin.ext; rw [cycleLatchAut_step_false_val]; dsimp [m]; split_ifs <;> omega
        rw [hs, hmid1]
      have hvL : M.eval ⟨m + r_star, by omega⟩ ([true] ++ List.replicate (m - 1) false) =
          ⟨m + 1, by omega⟩ := by
        rw [Semiautomaton.eval_append, Semiautomaton.eval_singleton]
        have hs : M.step ⟨m + r_star, by omega⟩ true = ⟨(n - a) + r_star, by omega⟩ := by
          apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
        rw [hs]
        apply Fin.ext
        change ((cycleLatchAut n a ha hm).eval ⟨(n - a) + r_star, by omega⟩
          (List.replicate (m - 1) false)).1 = (n - a) + 1
        rw [cycleLatchAut_eval_rep_false_cycle ha hm r_star (m - 1) hr_lt, hr_mod]
      have hvR : M.eval ⟨m, by omega⟩ ([true] ++ List.replicate (m - 1) false) =
          ⟨m - 1, by omega⟩ := by
        rw [Semiautomaton.eval_append, Semiautomaton.eval_singleton]
        have hs : M.step ⟨m, by omega⟩ true = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
        rw [hs]
        apply Fin.ext
        have h := cycleLatchAut_eval_rep_false_low ha hm (i := 0) (t := m - 1) (by omega)
        dsimp [M, m] at h ⊢
        omega
      refine ⟨(u1 ++ ([true] ++ List.replicate (m - 1) false)) ++ [true], ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_append, huL, hvL,
        Semiautomaton.eval_append, Semiautomaton.eval_append, huR, hvR,
        Semiautomaton.eval_singleton, Semiautomaton.eval_singleton,
        hmerge_pair_m1_mp1.2, hmerge_pair_m1_mp1.1]
  intro p q
  let p₁ := M.eval p (List.replicate m false)
  let q₁ := M.eval q (List.replicate m false)
  have hp₁ : m ≤ p₁.1 := hinA p
  have hq₁ : m ≤ q₁.1 := hinA q
  by_cases heq1 : p₁ = q₁
  · exact ⟨List.replicate m false, heq1⟩
  · let rot := (a - (p₁.1 - m)) % a
    have hp₂ : M.eval p₁ (List.replicate rot false) = ⟨m, by omega⟩ := by
      have hp_eq : p₁ = ⟨(n - a) + (p₁.1 - m), by omega⟩ := by
        apply Fin.ext; dsimp [m]; omega
      rw [hp_eq]
      apply Fin.ext
      change ((cycleLatchAut n a ha hm).eval ⟨(n - a) + (p₁.1 - m), by omega⟩
        (List.replicate rot false)).1 = n - a
      rw [cycleLatchAut_eval_rep_false_cycle ha hm (p₁.1 - m) rot (by omega)]
      have h0 : (p₁.1 - m + rot) % a = 0 := by
        dsimp [rot]
        rw [Nat.add_mod_mod, show p₁.1 - m + (a - (p₁.1 - m)) = a by omega, Nat.mod_self]
      rw [h0, Nat.add_zero]
    let q₂ := M.eval q₁ (List.replicate rot false)
    have hq₂_ge : m ≤ q₂.1 := by
      have hq_eq : q₁ = ⟨(n - a) + (q₁.1 - m), by omega⟩ := by
        apply Fin.ext; dsimp [m]; omega
      change m ≤ (M.eval q₁ (List.replicate rot false)).1
      rw [hq_eq]
      have h := cycleLatchAut_eval_rep_false_cycle ha hm (q₁.1 - m) rot (by omega)
      dsimp [M, m] at h ⊢
      omega
    by_cases heq2 : q₂ = ⟨m, by omega⟩
    · refine ⟨List.replicate m false ++ List.replicate rot false, ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_append]
      change M.eval p₁ (List.replicate rot false) = q₂
      rw [hp₂, heq2]
    · let r := q₂.1 - m
      have hr1 : 1 ≤ r := by
        have hne_val : q₂.1 ≠ m := fun h => heq2 (Fin.ext h)
        omega
      have hra : r < a := by omega
      have hq₂_eq : q₂ = ⟨m + r, by omega⟩ := by apply Fin.ext; dsimp [r]; omega
      rcases hreach_to_last (a - 1 - r) r hr1 hra rfl with ⟨w₃, hw₃L, hw₃R⟩
      rcases hmerge_last with ⟨w₄, hw₄⟩
      refine ⟨((List.replicate m false ++ List.replicate rot false) ++ w₃) ++ w₄, ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_append, Semiautomaton.eval_append,
        Semiautomaton.eval_append, Semiautomaton.eval_append, Semiautomaton.eval_append]
      change M.eval (M.eval (M.eval p₁ (List.replicate rot false)) w₃) w₄ =
        M.eval (M.eval q₂ w₃) w₄
      rw [hp₂, hq₂_eq, hw₃L, hw₃R, hw₄]

theorem cycleLatchAut_lower {n a : ℕ} (ha : 2 ≤ a) (hm : 3 ≤ n - a) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = a + 1 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < n - a → ¬ M.AvoidsOrCompresses S A w := by
  let m := n - a
  let M := cycleLatchAut n a ha hm
  let A : Finset (Fin n) := finIco n m n (le_refl n)
  have hAcard : A.card = a := by
    rw [card_finIco (by omega) (le_refl n)]
    omega
  let setAt : (j : ℕ) → j < m → Finset (Fin n) := fun j hj =>
    insert ⟨j, by omega⟩ A
  let S := setAt 0 (by omega)
  have hset_card : ∀ (j : ℕ) (hj : j < m), (setAt j hj).card = a + 1 := by
    intro j hj
    dsimp [setAt]
    rw [Finset.card_insert_of_notMem, hAcard]
    rw [mem_finIco]
    dsimp
    omega
  have hA_sub : ∀ (j : ℕ) (hj : j < m), A ⊆ setAt j hj := by
    intro j hj
    exact Finset.subset_insert _ A
  have hAS : A ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hA_sub 0 (by omega), ?_⟩
    intro heq
    have hc := congr_arg Finset.card heq
    have hSc : S.card = a + 1 := hset_card 0 (by omega)
    omega
  have hA_false : M.evalSet A [false] = A := by
    ext x
    simp only [Semiautomaton.mem_evalSet, Semiautomaton.eval_singleton, A, mem_finIco]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [cycleLatchAut_step_false_val]
      split_ifs <;> omega
    · intro hx
      by_cases hxm : x.1 = m
      · refine ⟨⟨n - 1, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
        rw [cycleLatchAut_step_false_val]; dsimp; split_ifs <;> omega
      · refine ⟨⟨x.1 - 1, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
        rw [cycleLatchAut_step_false_val]; dsimp; split_ifs <;> omega
  refine ⟨M, S, A, cycleLatchAut_stronglyConnected ha hm, cycleLatchAut_synchronizing ha hm,
    hset_card 0 (by omega), hAcard, nonempty_finIco (by omega) (le_refl n), hAS, ?_⟩
  have hreach : ∀ w : List Bool, w.length ≤ m - 1 →
      ∃ (j : ℕ) (hj : j < m), j ≤ w.length ∧ M.evalSet S w = setAt j hj := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        intro _
        exact ⟨0, by omega, le_refl 0, by simp [S]⟩
    | append_singleton u b ih =>
        intro hlen
        simp only [List.length_append, List.length_singleton] at hlen
        rcases ih (by omega) with ⟨j, hj, hj_le, hEq⟩
        have hj_lt : j < m - 1 := by omega
        rw [Semiautomaton.evalSet_append, hEq]
        cases b
        · refine ⟨j + 1, by omega, by simp; omega, ?_⟩
          change M.evalSet (insert (⟨j, by omega⟩ : Fin n) A) [false] =
            insert (⟨j + 1, by omega⟩ : Fin n) A
          have hsplit : insert (⟨j, by omega⟩ : Fin n) A = {⟨j, by omega⟩} ∪ A := by
            ext q; simp
          rw [hsplit, Semiautomaton.evalSet_union, hA_false]
          have hsing : M.evalSet {⟨j, by omega⟩} [false] = {⟨j + 1, by omega⟩} := by
            ext x
            simp only [Semiautomaton.evalSet, Finset.image_singleton, Finset.mem_singleton,
              Semiautomaton.eval_singleton, Fin.ext_iff, cycleLatchAut_step_false_val, M]
            have hjn : j + 1 < n := by omega
            simp [hjn]
          rw [hsing]
          ext q; simp
        · refine ⟨0, by omega, by simp, ?_⟩
          ext x
          simp only [setAt, Semiautomaton.mem_evalSet, Semiautomaton.eval_singleton,
            Finset.mem_insert, A, mem_finIco]
          constructor
          · rintro ⟨q, rfl | hqA, rfl⟩
            · right
              rw [cycleLatchAut_step_true_val]
              have hj2 : j + 2 ≤ n - a := by omega
              simp only [hj2, ↓reduceIte]
              omega
            · by_cases hqm : q.1 = m
              · left
                apply Fin.ext
                rw [cycleLatchAut_step_true_val]
                dsimp
                split_ifs <;> omega
              · right
                have hval : (M.step q true).1 = q.1 := by
                  rw [cycleLatchAut_step_true_val]
                  split_ifs <;> omega
                rw [hval]
                exact hqA
          · rintro (rfl | hxA)
            · refine ⟨⟨m, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, Fin.ext ?_⟩
              rw [cycleLatchAut_step_true_val]; dsimp [m]; split_ifs <;> omega
            · by_cases hxm : x.1 = m
              · refine ⟨⟨j, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
                rw [cycleLatchAut_step_true_val]; dsimp; split_ifs <;> omega
              · refine ⟨x, Or.inr hxA, Fin.ext ?_⟩
                rw [cycleLatchAut_step_true_val]; split_ifs <;> omega
  intro w hw hav
  rcases hreach w (by omega) with ⟨j, hj, _, hEq⟩
  unfold Semiautomaton.AvoidsOrCompresses at hav
  rw [hEq] at hav
  rcases hav with h1 | h2
  · exact h1 (hA_sub j hj)
  · rw [hset_card j hj, hset_card 0 (by omega)] at h2
    omega

/-- **Theorem 4(i) (`s = a + 1` Sharpness of `n - a` Across All `n ≥ 3, 1 ≤ a ≤ n - 2`)**:
For every `n ≥ 3` and every `1 ≤ a ≤ n - 2`, there exists a strongly connected synchronizing
binary `n`-state semiautomaton achieving avoid-or-compress threshold `n - a` at
`(|S|, |A|) = (a + 1, a)`. -/
theorem gap_one_lower {n a : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 2) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = a + 1 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < n - a → ¬ M.AvoidsOrCompresses S A w := by
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    exact szykulaFig2Aut_lower hn
  · by_cases hm2 : n - a = 2
    · rcases cernyAut_corank_one_lower hn ha1 ha_ub with
        ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hlow⟩
      refine ⟨M, S, A, hsc, hsy, by omega, hAc, hAne, hAS, ?_⟩
      have hmin : min (n - a) 3 = n - a := by omega
      rw [hmin] at hlow
      exact hlow
    · exact cycleLatchAut_lower (by omega) (by omega)

end AvoidCompress

end
