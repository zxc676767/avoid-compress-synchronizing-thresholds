module

public import AvoidCompress.FunnelFamily

@[expose] public section

/-!
# Cycle-Spliced Corank-2 Extremal Automata, Theorem 3, Theorem 4(iii), and Theorem 5

This module completes the resolution of Szykuła's Open Problem 4:
1. **Universal Cycle-Splicing Framework (`splicedFromNat`)**: Lifts finite base witnesses at a
   `β`-fixed state `q_star` to infinite 2-letter strongly connected synchronizing families across
   all `n ≥ n₀` while preserving avoid-or-compress lower bounds on `{q_star} ∪ [n₀, n)`.
2. **Theorem 2 (`theorem2_corank_zero_exact`, `theorem2_corank_one_exact`)**: Exact unified
   thresholds at Corank 0 (`1`) and Corank 1 (`min (n - a) 3`).
3. **Theorem 3 (`theorem3_corank_two_exact`)**: For ALL `n ≥ 4` and ALL `1 ≤ a ≤ n - 3`, the
   tight avoid-or-compress threshold at Corank 2 (`|S| = n - 2`) is `min (n - a) 6`.
4. **Theorem 4 (`theorem4_gap_one_exact`, `theorem4_gap_two_exact`, `theorem4_gap_three_exact`)**:
   Sharpness of `n - a` in strongly connected binary synchronizing automata for `s = a + 1`,
   `s = a + 2`, and `s = a + 3`.
5. **Theorem 5 (`theorem5_complete_classification_le_seven`)**: Across ALL `56` valid parameter
   triples `(n, s, a)` with `2 ≤ n ≤ 7` and `1 ≤ a < s ≤ n`, the tight avoid-or-compress
   threshold in both synchronizing and strongly connected binary synchronizing automata is
   `min (n - a) (Nat.choose (n - s + 2) 2)`.
-/

namespace AvoidCompress

/-! ## Decidable Bounded Word Checkers over `Bool` -/

/-- Returns `true` iff `P w = true` for every binary word `w` with `w.length < d`. -/
def allWordsBelow : ℕ → (List Bool → Bool) → Bool
  | 0, _ => true
  | d + 1, P =>
      P [] && allWordsBelow d (fun w => P (false :: w)) &&
        allWordsBelow d (fun w => P (true :: w))

theorem allWordsBelow_iff :
    ∀ (d : ℕ) (P : List Bool → Bool),
      allWordsBelow d P = true ↔ ∀ w : List Bool, w.length < d → P w = true
  | 0, _ => by
      simp [allWordsBelow]
  | d + 1, P => by
      simp only [allWordsBelow, Bool.and_eq_true, allWordsBelow_iff d]
      constructor
      · rintro ⟨⟨hnil, hfalse⟩, htrue⟩ w hw
        cases w with
        | nil => exact hnil
        | cons b rest =>
            simp only [List.length_cons] at hw
            cases b
            · exact hfalse rest (by omega)
            · exact htrue rest (by omega)
      · intro hall
        refine ⟨⟨hall [] (by simp), ?_⟩, ?_⟩
        · intro w hw; exact hall (false :: w) (by simp; omega)
        · intro w hw; exact hall (true :: w) (by simp; omega)

/-- Returns `true` iff `P w = true` for at least one binary word `w` with `w.length < d`. -/
def existsWordBelow : ℕ → (List Bool → Bool) → Bool
  | 0, _ => false
  | d + 1, P =>
      P [] || existsWordBelow d (fun w => P (false :: w)) ||
        existsWordBelow d (fun w => P (true :: w))

theorem existsWordBelow_iff :
    ∀ (d : ℕ) (P : List Bool → Bool),
      existsWordBelow d P = true ↔ ∃ w : List Bool, w.length < d ∧ P w = true
  | 0, _ => by
      simp [existsWordBelow]
  | d + 1, P => by
      simp only [existsWordBelow, Bool.or_eq_true, existsWordBelow_iff d]
      constructor
      · rintro ((hnil | ⟨w, hw, hfw⟩) | ⟨w, hw, htw⟩)
        · exact ⟨[], by simp, hnil⟩
        · exact ⟨false :: w, by simp; omega, hfw⟩
        · exact ⟨true :: w, by simp; omega, htw⟩
      · rintro ⟨w, hw, hPw⟩
        cases w with
        | nil => exact Or.inl (Or.inl hPw)
        | cons b rest =>
            simp only [List.length_cons] at hw
            cases b
            · exact Or.inl (Or.inr ⟨rest, by omega, hPw⟩)
            · exact Or.inr ⟨rest, by omega, hPw⟩

/-! ## Universal Cycle-Splicing Framework -/

/-- Base binary semiautomaton on `Fin n₀` from `ℕ → ℕ` transition tables. -/
def baseFromNat (n₀ : ℕ) (alpha₀ beta₀ : ℕ → ℕ)
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) :
    Semiautomaton (Fin n₀) Bool where
  step i b :=
    match b with
    | false => ⟨alpha₀ i.1, hα i.1 i.2⟩
    | true  => ⟨beta₀ i.1, hβ i.1 i.2⟩

/-- Cycle-spliced binary semiautomaton on `Fin n` (`n ≥ n₀`) lengthening `alpha₀` at `q_star`
into `q_star → n₀ → n₀ + 1 → ... → n - 1 → alpha₀ q_star` and fixing `[n₀, n)` under `true`. -/
def splicedFromNat (n₀ : ℕ) (alpha₀ beta₀ : ℕ → ℕ) (q_star : ℕ)
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    (n : ℕ) (hn : n₀ ≤ n) : Semiautomaton (Fin n) Bool where
  step i b :=
    match b with
    | false =>
        ⟨if i.1 < n₀ then
           if i.1 = q_star ∧ n₀ < n then n₀ else alpha₀ i.1
         else if i.1 + 1 < n then i.1 + 1
         else alpha₀ q_star,
         by
           split_ifs with h1 h2 h3
           · exact h2.2
           · exact lt_of_lt_of_le (hα i.1 h1) hn
           · exact h3
           · exact lt_of_lt_of_le (hα q_star hq) hn⟩
    | true =>
        ⟨if i.1 < n₀ then beta₀ i.1 else i.1,
         by
           split_ifs with h1
           · exact lt_of_lt_of_le (hβ i.1 h1) hn
           · exact i.2⟩

@[simp]
theorem splicedFromNat_step_false_val {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    {n : ℕ} (hn : n₀ ≤ n) (i : Fin n) :
    ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step i false).1 =
      if i.1 < n₀ then
        if i.1 = q_star ∧ n₀ < n then n₀ else alpha₀ i.1
      else if i.1 + 1 < n then i.1 + 1
      else alpha₀ q_star := rfl

@[simp]
theorem splicedFromNat_step_true_val {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    {n : ℕ} (hn : n₀ ≤ n) (i : Fin n) :
    ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step i true).1 =
      if i.1 < n₀ then beta₀ i.1 else i.1 := rfl

/-- Check that executing `w` from `u : Fin n₀` in `M₀` never applies `false` while at `q_star`. -/
def safeBaseRun {n₀ : ℕ} (M₀ : Semiautomaton (Fin n₀) Bool) (q_star : Fin n₀) :
    Fin n₀ → List Bool → Bool
  | _, [] => true
  | u, b :: w =>
      (!(b == false && u == q_star)) && safeBaseRun M₀ q_star (M₀.step u b) w

/-- Safe trajectories in `baseFromNat` execute identically in `splicedFromNat` for all `n ≥ n₀`. -/
theorem splicedFromNat_eval_of_safeBaseRun {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    {n : ℕ} (hn : n₀ ≤ n) :
    ∀ (w : List Bool) (u : Fin n₀),
      safeBaseRun (baseFromNat n₀ alpha₀ beta₀ hα hβ) ⟨q_star, hq⟩ u w = true →
      (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval (Fin.castLE hn u) w =
        Fin.castLE hn ((baseFromNat n₀ alpha₀ beta₀ hα hβ).eval u w)
  | [], _, _ => rfl
  | b :: w, u, hsafe => by
      simp only [safeBaseRun, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
      rcases hsafe with ⟨hhead, hrest⟩
      rw [Semiautomaton.eval_cons, Semiautomaton.eval_cons]
      have hstep_eq :
          (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).step (Fin.castLE hn u) b =
          Fin.castLE hn ((baseFromNat n₀ alpha₀ beta₀ hα hβ).step u b) := by
        cases b
        · have hne : u.1 ≠ q_star := by
            intro heq
            have huq : u = ⟨q_star, hq⟩ := Fin.ext heq
            simp [huq] at hhead
          apply Fin.ext
          rw [splicedFromNat_step_false_val]
          simp [u.2, hne, baseFromNat]
        · apply Fin.ext
          rw [splicedFromNat_step_true_val]
          simp [u.2, baseFromNat]
      rw [hstep_eq]
      exact splicedFromNat_eval_of_safeBaseRun hα hβ hq hn w _ hrest

/-- Lifted subset `T₀ ∪ [n₀, n) ⊆ Fin n` of a base subset `T₀ ⊆ Fin n₀`. -/
def spliceLiftSet {n₀ n : ℕ} (hn : n₀ ≤ n) (T₀ : Finset (Fin n₀)) : Finset (Fin n) :=
  T₀.image (Fin.castLE hn) ∪ finIco n n₀ n (le_refl n)

@[simp]
theorem mem_spliceLiftSet {n₀ n : ℕ} {hn : n₀ ≤ n} {T₀ : Finset (Fin n₀)} {x : Fin n} :
    x ∈ spliceLiftSet hn T₀ ↔ (∃ hlt : x.1 < n₀, (⟨x.1, hlt⟩ : Fin n₀) ∈ T₀) ∨ n₀ ≤ x.1 := by
  simp only [spliceLiftSet, Finset.mem_union, Finset.mem_image, mem_finIco]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨hge, _⟩)
    · exact Or.inl ⟨q.2, hq⟩
    · exact Or.inr hge
  · rintro (⟨hlt, hq⟩ | hge)
    · exact Or.inl ⟨⟨x.1, hlt⟩, hq, Fin.ext rfl⟩
    · exact Or.inr ⟨hge, x.2⟩

theorem card_spliceLiftSet {n₀ n : ℕ} (hn : n₀ ≤ n) (T₀ : Finset (Fin n₀)) :
    (spliceLiftSet hn T₀).card = T₀.card + (n - n₀) := by
  unfold spliceLiftSet
  have hdisj : Disjoint (T₀.image (Fin.castLE hn)) (finIco n n₀ n (le_refl n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨q, _, rfl⟩
    rw [mem_finIco] at hx2
    have hq : q.1 < n₀ := q.2
    dsimp at hx2
    omega
  have hinj : Function.Injective (Fin.castLE hn) := by
    intro u v h
    exact Fin.ext (Fin.mk.inj h)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    card_finIco hn (le_refl n)]

/-- Tail traversal along `n₀ → n₀ + 1 → ... → n - 1 → alpha₀ q_star` under `false`. -/
theorem splicedFromNat_eval_tail_false {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    {n : ℕ} (hn : n₀ ≤ n) :
    ∀ {x t : ℕ} (_hx : n₀ ≤ x) (_hxt : x + t < n),
      ((splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval
        ⟨x, by omega⟩ (List.replicate t false)).1 = x + t
  | _, 0, _, _ => by simp
  | x, t + 1, hx, hxt => by
      rw [Semiautomaton.eval_replicate_succ', splicedFromNat_step_false_val,
        splicedFromNat_eval_tail_false hα hβ hq hn hx (by omega)]
      split_ifs <;> omega

theorem splicedFromNat_eval_qstar_jump {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    {n : ℕ} (hn : n₀ ≤ n) :
    (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).eval
      ⟨q_star, by omega⟩ (List.replicate (n - n₀ + 1) false) =
      ⟨alpha₀ q_star, lt_of_lt_of_le (hα q_star hq) hn⟩ := by
  let M := splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn
  by_cases hgt : n₀ < n
  · have hsplit : List.replicate (n - n₀ + 1) false =
        ([false] ++ List.replicate (n - 1 - n₀) false) ++ [false] := by
      rw [show ([false] : List Bool) = List.replicate 1 false by rfl,
        ← List.replicate_add, ← List.replicate_add]
      congr 1; omega
    rw [hsplit]
    simp only [Semiautomaton.eval_append, Semiautomaton.eval_singleton]
    have hs1 : M.step ⟨q_star, by omega⟩ false = ⟨n₀, hgt⟩ := by
      apply Fin.ext; rw [splicedFromNat_step_false_val]; dsimp; split_ifs <;> omega
    change M.step (M.eval (M.step ⟨q_star, by omega⟩ false)
      (List.replicate (n - 1 - n₀) false)) false = _
    rw [hs1]
    have hs2 : M.eval ⟨n₀, hgt⟩ (List.replicate (n - 1 - n₀) false) = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      have hc := splicedFromNat_eval_tail_false hα hβ hq hn (x := n₀) (t := n - 1 - n₀)
        (le_refl n₀) (by omega)
      dsimp [M] at hc ⊢; omega
    rw [hs2]
    apply Fin.ext; rw [splicedFromNat_step_false_val]; dsimp; split_ifs <;> omega
  · have heq : n = n₀ := by omega
    subst heq
    simp only [Nat.sub_self, Nat.zero_add, List.replicate_one, Semiautomaton.eval_singleton]
    apply Fin.ext; rw [splicedFromNat_step_false_val]; dsimp; split_ifs <;> omega

/-- General strong-connectivity lifting from `baseFromNat` to `splicedFromNat` for all `n ≥ n₀`. -/
theorem splicedFromNat_stronglyConnected {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    (hbase_sc : (baseFromNat n₀ alpha₀ beta₀ hα hβ).IsStronglyConnected)
    {n : ℕ} (hn : n₀ ≤ n) :
    (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).IsStronglyConnected := by
  let M₀ := baseFromNat n₀ alpha₀ beta₀ hα hβ
  let M := splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn
  have hsim_step : ∀ (u : Fin n₀) (b : Bool),
      ∃ w : List Bool, M.eval (Fin.castLE hn u) w = Fin.castLE hn (M₀.step u b) := by
    intro u b
    cases b
    · by_cases huq : u.1 = q_star
      · refine ⟨List.replicate (n - n₀ + 1) false, ?_⟩
        have hu_eq : Fin.castLE hn u = ⟨q_star, by omega⟩ := Fin.ext huq
        rw [hu_eq]
        have hj := splicedFromNat_eval_qstar_jump hα hβ hq hn
        convert hj using 1
        exact Fin.ext (by dsimp [M₀, baseFromNat]; rw [huq])
      · refine ⟨[false], Fin.ext ?_⟩
        rw [Semiautomaton.eval_singleton, splicedFromNat_step_false_val]
        simp [u.2, huq, M₀, baseFromNat]
    · refine ⟨[true], Fin.ext ?_⟩
      rw [Semiautomaton.eval_singleton, splicedFromNat_step_true_val]
      simp [u.2, M₀, baseFromNat]
  have hsim_word : ∀ (w₀ : List Bool) (u : Fin n₀),
      ∃ w : List Bool, M.eval (Fin.castLE hn u) w = Fin.castLE hn (M₀.eval u w₀) := by
    intro w₀
    induction w₀ with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons b rest ih =>
        intro u
        rcases hsim_step u b with ⟨w₁, hw₁⟩
        rcases ih (M₀.step u b) with ⟨w₂, hw₂⟩
        exact ⟨w₁ ++ w₂, by rw [Semiautomaton.eval_append, hw₁, hw₂]; rfl⟩
  have h_enter_base : ∀ p : Fin n, ∃ (u : Fin n₀) (w₁ : List Bool),
      M.eval p w₁ = Fin.castLE hn u := by
    intro p
    by_cases hp : p.1 < n₀
    · exact ⟨⟨p.1, hp⟩, [], Fin.ext rfl⟩
    · refine ⟨⟨alpha₀ q_star, hα q_star hq⟩, List.replicate (n - 1 - p.1) false ++ [false], ?_⟩
      rw [Semiautomaton.eval_append]
      have h1 : M.eval p (List.replicate (n - 1 - p.1) false) = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        have hc := splicedFromNat_eval_tail_false hα hβ hq hn (x := p.1) (t := n - 1 - p.1)
          (by omega) (by omega)
        dsimp [M] at hc ⊢; omega
      rw [h1, Semiautomaton.eval_singleton]
      apply Fin.ext; rw [splicedFromNat_step_false_val]; dsimp; split_ifs <;> omega
  have h_from_base : ∀ q : Fin n, ∃ (v : Fin n₀) (w₃ : List Bool),
      M.eval (Fin.castLE hn v) w₃ = q := by
    intro q
    by_cases hq_lt : q.1 < n₀
    · exact ⟨⟨q.1, hq_lt⟩, [], Fin.ext rfl⟩
    · refine ⟨⟨q_star, hq⟩, [false] ++ List.replicate (q.1 - n₀) false, ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_singleton]
      have hgt : n₀ < n := by omega
      have hs1 : M.step (Fin.castLE hn ⟨q_star, hq⟩) false = ⟨n₀, hgt⟩ := by
        apply Fin.ext; rw [splicedFromNat_step_false_val]; dsimp; split_ifs <;> omega
      rw [hs1]
      apply Fin.ext
      have hc := splicedFromNat_eval_tail_false hα hβ hq hn (x := n₀) (t := q.1 - n₀)
        (le_refl n₀) (by omega)
      dsimp [M] at hc ⊢; omega
  intro p q
  rcases h_enter_base p with ⟨u, w₁, hw₁⟩
  rcases h_from_base q with ⟨v, w₃, hw₃⟩
  rcases hbase_sc u v with ⟨w₀, hw₀⟩
  rcases hsim_word w₀ u with ⟨w₂, hw₂⟩
  refine ⟨(w₁ ++ w₂) ++ w₃, ?_⟩
  rw [Semiautomaton.eval_append, Semiautomaton.eval_append, hw₁, hw₂, hw₀, hw₃]

/-- One-step subset lifting under `true` (`β`) and `false` (`α`, when `q_star ∈ T₀`). -/
theorem splicedFromNat_evalSet_lift_step {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    {n : ℕ} (hn : n₀ ≤ n) (T₀ : Finset (Fin n₀)) (hqT : ⟨q_star, hq⟩ ∈ T₀) (b : Bool) :
    (splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn).evalSet (spliceLiftSet hn T₀) [b] =
      spliceLiftSet hn ((baseFromNat n₀ alpha₀ beta₀ hα hβ).evalSet T₀ [b]) := by
  let M₀ := baseFromNat n₀ alpha₀ beta₀ hα hβ
  let M := splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn
  cases b
  · ext x
    rw [Semiautomaton.mem_evalSet, mem_spliceLiftSet]
    simp only [Semiautomaton.eval_singleton, Semiautomaton.mem_evalSet]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_spliceLiftSet] at hp
      by_cases hx_lt : (M.step p false).1 < n₀
      · left
        refine ⟨hx_lt, ?_⟩
        have hstep_f : (M.step p false).1 =
            if p.1 < n₀ then if p.1 = q_star ∧ n₀ < n then n₀ else alpha₀ p.1
            else if p.1 + 1 < n then p.1 + 1 else alpha₀ q_star := rfl
        rcases hp with ⟨hp_lt, hpT⟩ | hp_ge
        · by_cases hpq : p.1 = q_star ∧ n₀ < n
          · exfalso
            rw [hstep_f] at hx_lt
            simp [hpq, hq] at hx_lt
          · refine ⟨⟨p.1, hp_lt⟩, hpT, Fin.ext ?_⟩
            dsimp [M₀, baseFromNat, M]
            simp [hp_lt, hpq]
        · refine ⟨⟨q_star, hq⟩, hqT, Fin.ext ?_⟩
          rw [hstep_f] at hx_lt
          have hnot_lt : ¬ p.1 < n₀ := by omega
          have hnot_next : ¬ p.1 + 1 < n := by
            intro hnext
            simp [hnot_lt, hnext] at hx_lt
            omega
          dsimp [M₀, baseFromNat, M]
          simp [hnot_lt, hnot_next]
      · right; exact Nat.le_of_not_lt hx_lt
    · rintro (⟨hx_lt, ⟨u, huT, hux⟩⟩ | hx_ge)
      · have hux_val : alpha₀ u.1 = x.1 := Fin.mk.inj hux
        by_cases huq : u.1 = q_star ∧ n₀ < n
        · refine ⟨⟨n - 1, by omega⟩, ?_, Fin.ext ?_⟩
          · rw [mem_spliceLiftSet]; right; dsimp; omega
          · rw [splicedFromNat_step_false_val]; dsimp
            have hnot1 : ¬ (n - 1 < n₀) := by omega
            have hnot2 : ¬ (n - 1 + 1 < n) := by omega
            simp [hnot1, hnot2, ← huq.1, hux_val]
        · refine ⟨Fin.castLE hn u, ?_, Fin.ext ?_⟩
          · rw [mem_spliceLiftSet]; left; exact ⟨u.2, huT⟩
          · rw [splicedFromNat_step_false_val]
            have hcast_val : (Fin.castLE hn u).1 = u.1 := rfl
            rw [hcast_val]
            split_ifs <;> omega
      · have hgt : n₀ < n := lt_of_le_of_lt hx_ge x.2
        by_cases hx0 : x.1 = n₀
        · refine ⟨⟨q_star, by omega⟩, ?_, Fin.ext ?_⟩
          · rw [mem_spliceLiftSet]; left; exact ⟨hq, hqT⟩
          · rw [splicedFromNat_step_false_val]; dsimp; simp [hq, hgt, hx0]
        · refine ⟨⟨x.1 - 1, by omega⟩, ?_, Fin.ext ?_⟩
          · rw [mem_spliceLiftSet]; right; dsimp; omega
          · rw [splicedFromNat_step_false_val]; dsimp
            have hnot1 : ¬ (x.1 - 1 < n₀) := by omega
            have hyes2 : x.1 - 1 + 1 < n := by omega
            simp [hnot1, hyes2]; omega
  · ext x
    rw [Semiautomaton.mem_evalSet, mem_spliceLiftSet]
    simp only [Semiautomaton.eval_singleton, Semiautomaton.mem_evalSet]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_spliceLiftSet] at hp
      rcases hp with ⟨hp_lt, hpT⟩ | hp_ge
      · left
        have hstep_val : (M.step p true).1 = beta₀ p.1 := by
          rw [splicedFromNat_step_true_val]; simp [hp_lt]
        have hx_lt : (M.step p true).1 < n₀ := by rw [hstep_val]; exact hβ p.1 hp_lt
        refine ⟨hx_lt, ⟨p.1, hp_lt⟩, hpT, Fin.ext ?_⟩
        dsimp [M₀, baseFromNat]; exact hstep_val.symm
      · right
        rw [splicedFromNat_step_true_val]
        have hnot : ¬ p.1 < n₀ := by omega
        simp [hnot, hp_ge]
    · rintro (⟨hx_lt, ⟨u, huT, hux⟩⟩ | hx_ge)
      · have hux_val : beta₀ u.1 = x.1 := Fin.mk.inj hux
        refine ⟨Fin.castLE hn u, ?_, Fin.ext ?_⟩
        · rw [mem_spliceLiftSet]; left; exact ⟨u.2, huT⟩
        · rw [splicedFromNat_step_true_val]
          simp [u.2, hux_val]
      · refine ⟨x, ?_, Fin.ext ?_⟩
        · rw [mem_spliceLiftSet]; right; exact hx_ge
        · rw [splicedFromNat_step_true_val]
          have hnot : ¬ x.1 < n₀ := by omega
          simp [hnot]

/-- Universal subset-lifting avoid-or-compress lower bound for `splicedFromNat` (`0 < d₀`). -/
theorem splicedFromNat_avoid_compress_lower {n₀ : ℕ} {alpha₀ beta₀ : ℕ → ℕ} {q_star d₀ : ℕ}
    (hα : ∀ i < n₀, alpha₀ i < n₀) (hβ : ∀ i < n₀, beta₀ i < n₀) (hq : q_star < n₀)
    (S₀ : Finset (Fin n₀)) (h2 : 2 ≤ S₀.card) (hd0 : 0 < d₀)
    (hbase : allWordsBelow d₀ (fun w =>
      (((baseFromNat n₀ alpha₀ beta₀ hα hβ).evalSet S₀ w).card == S₀.card) &&
      decide (⟨q_star, hq⟩ ∈ (baseFromNat n₀ alpha₀ beta₀ hα hβ).evalSet S₀ w)) = true)
    {n a : ℕ} (hn : n₀ ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - n₀ + 1) :
    let M := splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn
    let S := spliceLiftSet hn S₀
    let A := insert (⟨q_star, lt_of_lt_of_le hq hn⟩ : Fin n)
      (finIco n n₀ (n₀ + a - 1) (by omega))
    S.card = S₀.card + (n - n₀) ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < d₀ → ¬ M.AvoidsOrCompresses S A w := by
  let M₀ := baseFromNat n₀ alpha₀ beta₀ hα hβ
  let M := splicedFromNat n₀ alpha₀ beta₀ q_star hα hβ hq n hn
  let S := spliceLiftSet hn S₀
  let A := insert (⟨q_star, lt_of_lt_of_le hq hn⟩ : Fin n)
    (finIco n n₀ (n₀ + a - 1) (by omega))
  have hbase' := (allWordsBelow_iff d₀ _).mp hbase
  have hbase_prop : ∀ w : List Bool, w.length < d₀ →
      (M₀.evalSet S₀ w).card = S₀.card ∧ ⟨q_star, hq⟩ ∈ M₀.evalSet S₀ w := by
    intro w hw
    have h := hbase' w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h
  have hScard : S.card = S₀.card + (n - n₀) := card_spliceLiftSet hn S₀
  have hAcard : A.card = a := by
    dsimp [A]
    have hnot : (⟨q_star, lt_of_lt_of_le hq hn⟩ : Fin n) ∉
        finIco n n₀ (n₀ + a - 1) (by omega) := by
      rw [mem_finIco]; dsimp; omega
    rw [Finset.card_insert_of_notMem hnot, card_finIco (by omega) (by omega)]
    omega
  have hAne : A.Nonempty := Finset.insert_nonempty _ _
  have hA_in_lift : ∀ T₀ : Finset (Fin n₀), ⟨q_star, hq⟩ ∈ T₀ → A ⊆ spliceLiftSet hn T₀ := by
    intro T₀ hqT x hx
    dsimp [A] at hx
    rw [Finset.mem_insert, mem_finIco] at hx
    rw [mem_spliceLiftSet]
    rcases hx with rfl | ⟨hge, _⟩
    · left; exact ⟨hq, hqT⟩
    · right; exact hge
  have hqS₀ : ⟨q_star, hq⟩ ∈ S₀ := by
    simpa using (hbase_prop [] hd0).2
  have hAS : A ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hA_in_lift S₀ hqS₀, ?_⟩
    intro heq
    have hc := congr_arg Finset.card heq
    omega
  have hlift_word : ∀ w : List Bool, w.length < d₀ →
      M.evalSet S w = spliceLiftSet hn (M₀.evalSet S₀ w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        intro _; simp [S, M₀]
    | append_singleton u b ih =>
        intro hlen
        simp only [List.length_append, List.length_singleton] at hlen
        have hu_lt : u.length < d₀ := by omega
        rw [Semiautomaton.evalSet_append, ih hu_lt,
          splicedFromNat_evalSet_lift_step hα hβ hq hn (M₀.evalSet S₀ u)
            (hbase_prop u hu_lt).2 b,
          ← Semiautomaton.evalSet_append]
  refine ⟨hScard, hAcard, hAne, hAS, ?_⟩
  intro w hw hav
  change M.AvoidsOrCompresses S A w at hav
  rw [Semiautomaton.AvoidsOrCompresses, hlift_word w hw] at hav
  rcases hbase_prop w hw with ⟨hcard_w, hq_w⟩
  rcases hav with h1 | h2
  · exact h1 (hA_in_lift _ hq_w)
  · rw [card_spliceLiftSet hn, hcard_w, hScard] at h2
    omega

/-! ## Corank-2 Spliced Family 1: `w7Spliced` (`n ≥ 7`, `d = 6`, `1 ≤ a ≤ n - 6`) -/

def w7Alpha : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | 3 => 6
  | 4 => 5
  | 5 => 1
  | _ => 2

def w7Beta : ℕ → ℕ
  | 0 => 4
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 5
  | 5 => 6
  | _ => 0

theorem w7Alpha_lt (i : ℕ) (_hi : i < 7) : w7Alpha i < 7 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _ + 6 => simp [w7Alpha]

theorem w7Beta_lt (i : ℕ) (_hi : i < 7) : w7Beta i < 7 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _ + 6 => simp [w7Beta]

def baseW7 : Semiautomaton (Fin 7) Bool :=
  baseFromNat 7 w7Alpha w7Beta w7Alpha_lt w7Beta_lt

def w7Spliced (n : ℕ) (hn : 7 ≤ n) : Semiautomaton (Fin n) Bool :=
  splicedFromNat 7 w7Alpha w7Beta 1 w7Alpha_lt w7Beta_lt (by decide) n hn

private theorem baseW7_sc_dec :
    ∀ p q : Fin 7, existsWordBelow 8 (fun w => baseW7.eval p w == q) = true := by
  decide

theorem baseW7_stronglyConnected : baseW7.IsStronglyConnected := by
  intro p q
  rcases (existsWordBelow_iff 8 _).mp (baseW7_sc_dec p q) with ⟨w, _, hw⟩
  exact ⟨w, beq_iff_eq.mp hw⟩

theorem w7Spliced_stronglyConnected {n : ℕ} (hn : 7 ≤ n) :
    (w7Spliced n hn).IsStronglyConnected :=
  splicedFromNat_stronglyConnected w7Alpha_lt w7Beta_lt (by decide) baseW7_stronglyConnected hn

private theorem baseW7_safe_merges_dec :
    ∀ u v : Fin 7, u.1 ≠ 1 → v.1 ≠ 1 →
      existsWordBelow 10 (fun w =>
        safeBaseRun baseW7 ⟨1, by decide⟩ u w &&
        safeBaseRun baseW7 ⟨1, by decide⟩ v w &&
        (baseW7.eval u w == baseW7.eval v w)) = true := by
  decide

private def isW7Out (x : ℕ) : Prop :=
  x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 6

private theorem w7Spliced_out_false_inv {n : ℕ} (hn : 7 ≤ n) :
    ∀ (t : ℕ) {i : Fin n}, isW7Out i.1 → isW7Out (((w7Spliced n hn).eval i (List.replicate t false)).1)
  | 0, _, hi => hi
  | t + 1, i, hi => by
      rw [Semiautomaton.eval_replicate_succ]
      refine w7Spliced_out_false_inv hn t ?_
      change isW7Out ((splicedFromNat 7 w7Alpha w7Beta 1 w7Alpha_lt w7Beta_lt _ n hn).step i false).1
      rw [splicedFromNat_step_false_val]
      rcases hi with h0 | h2 | h3 | h6
      · rw [h0]; simp [w7Alpha, isW7Out]
      · rw [h2]; simp [w7Alpha, isW7Out]
      · rw [h3]; simp [w7Alpha, isW7Out]
      · rw [h6]; simp [w7Alpha, isW7Out]

private theorem w7Spliced_to_five {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (hnot : ¬ isW7Out i.1) :
    ∃ t : ℕ, (w7Spliced n hn).eval i (List.replicate t false) = ⟨5, by omega⟩ := by
  let M := w7Spliced n hn
  have hcases : i.1 = 5 ∨ i.1 = 4 ∨ i.1 = 1 ∨ 7 ≤ i.1 := by
    unfold isW7Out at hnot
    omega
  have h4_to_5 : M.step ⟨4, by omega⟩ false = ⟨5, by omega⟩ := by
    apply Fin.ext; simp [M, w7Spliced, w7Alpha]
  rcases hcases with h5 | h4 | h1 | h7
  · exact ⟨0, Fin.ext h5⟩
  · refine ⟨1, ?_⟩
    have hi4 : i = ⟨4, by omega⟩ := Fin.ext h4
    rw [hi4, List.replicate_one, Semiautomaton.eval_singleton, h4_to_5]
  · refine ⟨(n - 7 + 1) + 1, ?_⟩
    have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
    rw [hi1, Semiautomaton.eval_replicate_succ']
    have hj := splicedFromNat_eval_qstar_jump w7Alpha_lt w7Beta_lt (q_star := 1) (by decide) hn
    change M.step (M.eval ⟨1, by omega⟩ (List.replicate (n - 7 + 1) false)) false = _
    have hj' : M.eval ⟨1, by omega⟩ (List.replicate (n - 7 + 1) false) = ⟨4, by omega⟩ := by
      simpa [M, w7Spliced, w7Alpha] using hj
    rw [hj', h4_to_5]
  · refine ⟨(n - 1 - i.1) + 1 + 1, ?_⟩
    rw [Semiautomaton.eval_replicate_succ', Semiautomaton.eval_replicate_succ']
    have ht1 : M.eval i (List.replicate (n - 1 - i.1) false) = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      have hc := splicedFromNat_eval_tail_false w7Alpha_lt w7Beta_lt (q_star := 1) (by decide) hn
        (x := i.1) (t := n - 1 - i.1) h7 (by omega)
      dsimp [M, w7Spliced] at hc ⊢; omega
    rw [ht1]
    have ht2 : M.step ⟨n - 1, by omega⟩ false = ⟨4, by omega⟩ := by
      apply Fin.ext
      change ((splicedFromNat 7 w7Alpha w7Beta 1 w7Alpha_lt w7Beta_lt _ n hn).step ⟨n - 1, _⟩ false).1 = 4
      rw [splicedFromNat_step_false_val]; dsimp
      have hn7 : ¬ (n - 1 < 7) := by omega
      have hn1 : ¬ (n - 1 + 1 < n) := by omega
      simp [hn7, hn1, w7Alpha]
    rw [ht2, h4_to_5]

theorem w7Spliced_synchronizing {n : ℕ} (hn : 7 ≤ n) :
    (w7Spliced n hn).IsSynchronizing := by
  let M := w7Spliced n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Semiautomaton.isSynchronizing_iff_pairsSynchronizable]
  have hmerge_base_non1 : ∀ p q : Fin n, p.1 < 7 → p.1 ≠ 1 → q.1 < 7 → q.1 ≠ 1 →
      ∃ w : List Bool, M.eval p w = M.eval q w := by
    intro p q hp7 hp1 hq7 hq1
    let u : Fin 7 := ⟨p.1, hp7⟩
    let v : Fin 7 := ⟨q.1, hq7⟩
    rcases (existsWordBelow_iff 10 _).mp (baseW7_safe_merges_dec u v hp1 hq1) with ⟨w, _, hw⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨hsu, hsv⟩, hmer⟩
    have hpu : p = Fin.castLE hn u := Fin.ext rfl
    have hqv : q = Fin.castLE hn v := Fin.ext rfl
    refine ⟨w, ?_⟩
    rw [hpu, hqv]
    change (splicedFromNat 7 w7Alpha w7Beta 1 w7Alpha_lt w7Beta_lt (by decide) n hn).eval
        (Fin.castLE hn u) w =
      (splicedFromNat 7 w7Alpha w7Beta 1 w7Alpha_lt w7Beta_lt (by decide) n hn).eval
        (Fin.castLE hn v) w
    rw [splicedFromNat_eval_of_safeBaseRun w7Alpha_lt w7Beta_lt (by decide) hn w u hsu,
      splicedFromNat_eval_of_safeBaseRun w7Alpha_lt w7Beta_lt (by decide) hn w v hsv]
    exact congr_arg (Fin.castLE hn) hmer
  have hout_bounds : ∀ x : ℕ, isW7Out x → x < 7 ∧ x ≠ 1 := by
    intro x hx; unfold isW7Out at hx; omega
  have hmerge_in_out : ∀ x y : Fin n, ¬ isW7Out x.1 → isW7Out y.1 →
      ∃ w : List Bool, M.eval x w = M.eval y w := by
    intro x y hx hy
    rcases w7Spliced_to_five hn hx with ⟨t, ht⟩
    let w₁ := List.replicate t false
    have hy' : isW7Out (M.eval y w₁).1 := w7Spliced_out_false_inv hn t hy
    rcases hout_bounds _ hy' with ⟨hy7, hy1⟩
    rcases hmerge_base_non1 ⟨5, by omega⟩ (M.eval y w₁) (by dsimp; omega) (by dsimp; omega) hy7 hy1
      with ⟨w₂, hw₂⟩
    refine ⟨w₁ ++ w₂, ?_⟩
    rw [Semiautomaton.eval_append, Semiautomaton.eval_append, ht, hw₂]
  intro p q
  by_cases hp : isW7Out p.1
  · by_cases hq : isW7Out q.1
    · exact hmerge_base_non1 p q (hout_bounds _ hp).1 (hout_bounds _ hp).2
        (hout_bounds _ hq).1 (hout_bounds _ hq).2
    · rcases hmerge_in_out q p hq hp with ⟨w, hw⟩
      exact ⟨w, hw.symm⟩
  · by_cases hq : isW7Out q.1
    · exact hmerge_in_out p q hp hq
    · rcases w7Spliced_to_five hn hp with ⟨t, ht⟩
      let w₁ := List.replicate t false
      let q₁ := M.eval q w₁
      by_cases hq1_eq5 : q₁ = ⟨5, by omega⟩
      · refine ⟨w₁, ?_⟩; rw [ht]; exact hq1_eq5.symm
      · by_cases hq1_base : q₁.1 < 7 ∧ q₁.1 ≠ 1
        · rcases hmerge_base_non1 ⟨5, by omega⟩ q₁ (by dsimp; omega) (by dsimp; omega)
            hq1_base.1 hq1_base.2 with ⟨w₂, hw₂⟩
          exact ⟨w₁ ++ w₂, by rw [Semiautomaton.eval_append, Semiautomaton.eval_append, ht, hw₂]⟩
        · have hq1_fix_set : q₁.1 = 1 ∨ 7 ≤ q₁.1 := by omega
          have hs5 : M.step ⟨5, by omega⟩ true = ⟨6, by omega⟩ := by
            apply Fin.ext; simp [M, w7Spliced, w7Beta]
          have hsq1 : M.step q₁ true = q₁ := by
            apply Fin.ext
            change ((splicedFromNat 7 w7Alpha w7Beta 1 w7Alpha_lt w7Beta_lt _ n hn).step q₁ true).1 = q₁.1
            rw [splicedFromNat_step_true_val]
            rcases hq1_fix_set with h1 | h7
            · rw [h1]; simp [w7Beta]
            · have hn7 : ¬ q₁.1 < 7 := by omega
              simp [hn7]
          have hq1_not_out : ¬ isW7Out q₁.1 := by unfold isW7Out; omega
          have h6_out : isW7Out (⟨6, by omega⟩ : Fin n).1 := Or.inr (Or.inr (Or.inr rfl))
          rcases hmerge_in_out q₁ ⟨6, by omega⟩ hq1_not_out h6_out with ⟨w₂, hw₂⟩
          refine ⟨(w₁ ++ [true]) ++ w₂, ?_⟩
          rw [Semiautomaton.eval_append, Semiautomaton.eval_append,
            Semiautomaton.eval_append, Semiautomaton.eval_append]
          change M.eval (M.eval (M.eval p w₁) [true]) w₂ = M.eval (M.eval q₁ [true]) w₂
          rw [ht, Semiautomaton.eval_singleton, Semiautomaton.eval_singleton, hs5, hsq1, hw₂.symm]

private def w7BaseS0 : Finset (Fin 7) :=
  {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}

private theorem baseW7_lower_dec :
    allWordsBelow 6 (fun w =>
      ((baseW7.evalSet w7BaseS0 w).card == w7BaseS0.card) &&
      decide (⟨1, by decide⟩ ∈ baseW7.evalSet w7BaseS0 w)) = true := by
  decide

theorem w7Spliced_corank_two_lower {n a : ℕ} (hn : 7 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 6) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n - 2 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 6 → ¬ M.AvoidsOrCompresses S A w := by
  have hS0_card : w7BaseS0.card = 5 := by decide
  have hlow := splicedFromNat_avoid_compress_lower w7Alpha_lt w7Beta_lt (q_star := 1) (by decide)
    w7BaseS0 (by rw [hS0_card]; decide) (by decide) baseW7_lower_dec hn ha1 (by omega)
  rcases hlow with ⟨hSc, hAc, hAne, hAS, hno⟩
  refine ⟨w7Spliced n hn, _, _, w7Spliced_stronglyConnected hn, w7Spliced_synchronizing hn,
    by rw [hSc, hS0_card]; omega, hAc, hAne, hAS, hno⟩

/-! ## Corank-2 Spliced Family 2: `w6Spliced` (`n ≥ 6`, `d = 5`, `a = n - 5`) -/

def w6Alpha : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 3
  | 3 => 1
  | 4 => 5
  | _ => 4

def w6Beta : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 0
  | 3 => 3
  | 4 => 2
  | _ => 5

theorem w6Alpha_lt (i : ℕ) (_hi : i < 6) : w6Alpha i < 6 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => simp [w6Alpha]

theorem w6Beta_lt (i : ℕ) (_hi : i < 6) : w6Beta i < 6 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => simp [w6Beta]

def baseW6 : Semiautomaton (Fin 6) Bool :=
  baseFromNat 6 w6Alpha w6Beta w6Alpha_lt w6Beta_lt

def w6Spliced (n : ℕ) (hn : 6 ≤ n) : Semiautomaton (Fin n) Bool :=
  splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt (by decide) n hn

private theorem baseW6_sc_dec :
    ∀ p q : Fin 6, existsWordBelow 7 (fun w => baseW6.eval p w == q) = true := by
  decide

theorem baseW6_stronglyConnected : baseW6.IsStronglyConnected := by
  intro p q
  rcases (existsWordBelow_iff 7 _).mp (baseW6_sc_dec p q) with ⟨w, _, hw⟩
  exact ⟨w, beq_iff_eq.mp hw⟩

theorem w6Spliced_stronglyConnected {n : ℕ} (hn : 6 ≤ n) :
    (w6Spliced n hn).IsStronglyConnected :=
  splicedFromNat_stronglyConnected w6Alpha_lt w6Beta_lt (by decide) baseW6_stronglyConnected hn

private theorem baseW6_merge_5_1_dec :
    existsWordBelow 7 (fun w =>
      safeBaseRun baseW6 ⟨3, by decide⟩ ⟨5, by decide⟩ w &&
      safeBaseRun baseW6 ⟨3, by decide⟩ ⟨1, by decide⟩ w &&
      (baseW6.eval ⟨5, by decide⟩ w == baseW6.eval ⟨1, by decide⟩ w)) = true := by
  decide

private theorem baseW6_pairs_dec :
    ∀ u v : Fin 6, u.1 ≠ 3 → v.1 ≠ 3 →
      existsWordBelow 7 (fun w =>
        safeBaseRun baseW6 ⟨3, by decide⟩ u w &&
        safeBaseRun baseW6 ⟨3, by decide⟩ v w &&
        ((baseW6.eval u w == baseW6.eval v w) ||
         (baseW6.eval u w == ⟨4, by decide⟩ && baseW6.eval v w == ⟨3, by decide⟩))) = true := by
  decide

private def isW6Chain (x : ℕ) : Prop :=
  x = 3 ∨ 6 ≤ x

private def isW6Inv (x : ℕ) : Prop :=
  x = 0 ∨ x = 4 ∨ x = 5

private def w6TimeTo1 (n x : ℕ) : ℕ :=
  if x = 3 then n - 6 + 1 else n - x

private theorem w6Spliced_inv_false {n : ℕ} (hn : 6 ≤ n) :
    ∀ (t : ℕ) {i : Fin n}, isW6Inv i.1 → isW6Inv (((w6Spliced n hn).eval i (List.replicate t false)).1)
  | 0, _, hi => hi
  | t + 1, i, hi => by
      rw [Semiautomaton.eval_replicate_succ]
      refine w6Spliced_inv_false hn t ?_
      change isW6Inv ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step i false).1
      rw [splicedFromNat_step_false_val]
      rcases hi with h0 | h4 | h5
      · rw [h0]; simp [w6Alpha, isW6Inv]
      · rw [h4]; simp [w6Alpha, isW6Inv]
      · rw [h5]; simp [w6Alpha, isW6Inv]

private theorem w6Spliced_four_five_rep {n : ℕ} (hn : 6 ≤ n) :
    ∀ t : ℕ,
      ((w6Spliced n hn).eval ⟨4, by omega⟩ (List.replicate t false) = ⟨4, by omega⟩ ∧
       (w6Spliced n hn).eval ⟨5, by omega⟩ (List.replicate t false) = ⟨5, by omega⟩) ∨
      ((w6Spliced n hn).eval ⟨4, by omega⟩ (List.replicate t false) = ⟨5, by omega⟩ ∧
       (w6Spliced n hn).eval ⟨5, by omega⟩ (List.replicate t false) = ⟨4, by omega⟩)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | t + 1 => by
      have hs4 : (w6Spliced n hn).step ⟨4, by omega⟩ false = ⟨5, by omega⟩ := by
        apply Fin.ext; simp [w6Spliced, w6Alpha]
      have hs5 : (w6Spliced n hn).step ⟨5, by omega⟩ false = ⟨4, by omega⟩ := by
        apply Fin.ext; simp [w6Spliced, w6Alpha]
      rw [Semiautomaton.eval_replicate_succ', Semiautomaton.eval_replicate_succ']
      rcases w6Spliced_four_five_rep hn t with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · right; rw [h4, h5, hs4, hs5]; exact ⟨rfl, rfl⟩
      · left; rw [h4, h5, hs5, hs4]; exact ⟨rfl, rfl⟩

private theorem w6Spliced_chain_step {n : ℕ} (hn : 6 ≤ n) {i : Fin n} (hc : isW6Chain i.1) :
    if w6TimeTo1 n i.1 = 1 then ((w6Spliced n hn).step i false) = ⟨1, by omega⟩
    else isW6Chain ((w6Spliced n hn).step i false).1 ∧
      w6TimeTo1 n ((w6Spliced n hn).step i false).1 = w6TimeTo1 n i.1 - 1 := by
  by_cases ht1 : w6TimeTo1 n i.1 = 1
  · simp only [ht1, ↓reduceIte]
    apply Fin.ext
    change ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step i false).1 = 1
    rw [splicedFromNat_step_false_val]
    unfold w6TimeTo1 at ht1
    unfold isW6Chain at hc
    by_cases hi3 : i.1 = 3
    · have hn6 : n = 6 := by simp [hi3] at ht1; omega
      subst hn6; rw [hi3]; simp [w6Alpha]
    · have hi6 : 6 ≤ i.1 := by omega
      have hin1 : i.1 = n - 1 := by simp [hi3] at ht1; omega
      have hnot6 : ¬ i.1 < 6 := by omega
      have hnotn : ¬ i.1 + 1 < n := by omega
      simp [hnot6, hnotn, w6Alpha]
  · simp only [ht1, ↓reduceIte]
    change isW6Chain ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step i false).1 ∧
      w6TimeTo1 n ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step i false).1 =
        w6TimeTo1 n i.1 - 1
    rw [splicedFromNat_step_false_val]
    unfold w6TimeTo1 at ht1 ⊢
    unfold isW6Chain at hc ⊢
    by_cases hi3 : i.1 = 3
    · have hgt : 6 < n := by simp [hi3] at ht1; omega
      rw [hi3]; simp [hgt]
    · have hi6 : 6 ≤ i.1 := by omega
      have hlt_n1 : i.1 + 1 < n := by simp [hi3] at ht1; omega
      have hnot6 : ¬ i.1 < 6 := by omega
      simp only [hnot6, hlt_n1, ↓reduceIte]
      split_ifs <;> omega

private theorem w6Spliced_chain_before_hit {n : ℕ} (hn : 6 ≤ n) :
    ∀ (t : ℕ) {i : Fin n}, isW6Chain i.1 → t < w6TimeTo1 n i.1 →
      isW6Chain ((w6Spliced n hn).eval i (List.replicate t false)).1 ∧
      w6TimeTo1 n ((w6Spliced n hn).eval i (List.replicate t false)).1 = w6TimeTo1 n i.1 - t
  | 0, _, hc, _ => ⟨hc, by simp⟩
  | t + 1, i, hc, ht => by
      rw [Semiautomaton.eval_replicate_succ]
      have hne1 : w6TimeTo1 n i.1 ≠ 1 := by omega
      have hst := w6Spliced_chain_step hn hc
      simp only [hne1, ↓reduceIte] at hst
      rcases w6Spliced_chain_before_hit hn t hst.1 (by omega) with ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

private theorem w6Spliced_chain_at_hit {n : ℕ} (hn : 6 ≤ n) {i : Fin n} (hc : isW6Chain i.1) :
    (w6Spliced n hn).eval i (List.replicate (w6TimeTo1 n i.1) false) = ⟨1, by omega⟩ := by
  have hpos : 1 ≤ w6TimeTo1 n i.1 := by
    unfold w6TimeTo1; unfold isW6Chain at hc; have := i.2; split_ifs <;> omega
  have hsplit : w6TimeTo1 n i.1 = (w6TimeTo1 n i.1 - 1) + 1 := by omega
  rw [hsplit, Semiautomaton.eval_replicate_succ']
  rcases w6Spliced_chain_before_hit hn (w6TimeTo1 n i.1 - 1) hc (by omega) with ⟨hc', ht'⟩
  have h1 : w6TimeTo1 n ((w6Spliced n hn).eval i (List.replicate (w6TimeTo1 n i.1 - 1) false)).1 = 1 :=
    by omega
  have hst := w6Spliced_chain_step hn hc'
  simp only [h1, ↓reduceIte] at hst
  exact hst

theorem w6Spliced_synchronizing {n : ℕ} (hn : 6 ≤ n) :
    (w6Spliced n hn).IsSynchronizing := by
  let M := w6Spliced n hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Semiautomaton.isSynchronizing_iff_pairsSynchronizable]
  -- Step 1: Merge `(5, 1)` safely.
  have hmerge_5_1 : ∃ w : List Bool, M.eval ⟨5, by omega⟩ w = M.eval ⟨1, by omega⟩ w := by
    rcases (existsWordBelow_iff 7 _).mp baseW6_merge_5_1_dec with ⟨w, _, hw⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨hs5, hs1⟩, hmer⟩
    refine ⟨w, ?_⟩
    have h1 := splicedFromNat_eval_of_safeBaseRun w6Alpha_lt w6Beta_lt (q_star := 3) (by decide)
      hn w ⟨5, by decide⟩ hs5
    have h2 := splicedFromNat_eval_of_safeBaseRun w6Alpha_lt w6Beta_lt (q_star := 3) (by decide)
      hn w ⟨1, by decide⟩ hs1
    change (splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt (by decide) n hn).eval
        (Fin.castLE hn ⟨5, by decide⟩) w =
      (splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt (by decide) n hn).eval
        (Fin.castLE hn ⟨1, by decide⟩) w
    rw [h1, h2]
    exact congr_arg (Fin.castLE hn) hmer
  -- Step 2: Merge `(4, 3)` for all `n ≥ 6`.
  have hmerge_4_3 : ∃ w : List Bool, M.eval ⟨4, by omega⟩ w = M.eval ⟨3, by omega⟩ w := by
    let L := n - 6 + 1
    have h3_jump : M.eval ⟨3, by omega⟩ (List.replicate L false) = ⟨1, by omega⟩ := by
      have hj := splicedFromNat_eval_qstar_jump w6Alpha_lt w6Beta_lt (q_star := 3) (by decide) hn
      simpa [M, w6Spliced, w6Alpha, L] using hj
    rcases hmerge_5_1 with ⟨w₅₁, hw₅₁⟩
    rcases w6Spliced_four_five_rep hn L with ⟨h4_even, h5_even⟩ | ⟨h4_odd, _⟩
    · have hs45 : M.step ⟨4, by omega⟩ false = ⟨5, by omega⟩ := by
        apply Fin.ext; simp [M, w6Spliced, w6Alpha]
      have hs13 : M.step ⟨1, by omega⟩ false = ⟨3, by omega⟩ := by
        apply Fin.ext; simp [M, w6Spliced, w6Alpha]
      refine ⟨((List.replicate L false ++ [false]) ++ List.replicate L false) ++ w₅₁, ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_append, Semiautomaton.eval_append,
        h4_even, Semiautomaton.eval_singleton, hs45, h5_even,
        Semiautomaton.eval_append, Semiautomaton.eval_append, Semiautomaton.eval_append,
        h3_jump, Semiautomaton.eval_singleton, hs13, h3_jump, hw₅₁]
    · refine ⟨List.replicate L false ++ w₅₁, ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_append, h4_odd, h3_jump, hw₅₁]
  -- Step 3: Merge any `(p, q)` with `p.1 < 6 ∧ p.1 ≠ 3 ∧ q.1 < 6 ∧ q.1 ≠ 3`.
  have hmerge_base_non3 : ∀ p q : Fin n, p.1 < 6 → p.1 ≠ 3 → q.1 < 6 → q.1 ≠ 3 →
      ∃ w : List Bool, M.eval p w = M.eval q w := by
    intro p q hp6 hp3 hq6 hq3
    let u : Fin 6 := ⟨p.1, hp6⟩
    let v : Fin 6 := ⟨q.1, hq6⟩
    rcases (existsWordBelow_iff 7 _).mp (baseW6_pairs_dec u v hp3 hq3) with ⟨w, _, hw⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨⟨hsu, hsv⟩, hmer | ⟨hu4, hv3⟩⟩
    · have hpu : p = Fin.castLE hn u := Fin.ext rfl
      have hqv : q = Fin.castLE hn v := Fin.ext rfl
      refine ⟨w, ?_⟩
      rw [hpu, hqv]
      change (splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt (by decide) n hn).eval
          (Fin.castLE hn u) w =
        (splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt (by decide) n hn).eval
          (Fin.castLE hn v) w
      rw [splicedFromNat_eval_of_safeBaseRun w6Alpha_lt w6Beta_lt (by decide) hn w u hsu,
        splicedFromNat_eval_of_safeBaseRun w6Alpha_lt w6Beta_lt (by decide) hn w v hsv]
      exact congr_arg (Fin.castLE hn) hmer
    · rcases hmerge_4_3 with ⟨w₄₃, hw₄₃⟩
      have hpu : p = Fin.castLE hn u := Fin.ext rfl
      have hqv : q = Fin.castLE hn v := Fin.ext rfl
      refine ⟨w ++ w₄₃, ?_⟩
      rw [Semiautomaton.eval_append, Semiautomaton.eval_append, hpu, hqv]
      have hL := splicedFromNat_eval_of_safeBaseRun w6Alpha_lt w6Beta_lt (by decide) hn w u hsu
      have hR := splicedFromNat_eval_of_safeBaseRun w6Alpha_lt w6Beta_lt (by decide) hn w v hsv
      change M.eval ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt (by decide) n hn).eval
          (Fin.castLE hn u) w) w₄₃ =
        M.eval ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt (by decide) n hn).eval
          (Fin.castLE hn v) w) w₄₃
      rw [hL, hR]
      change M.eval (Fin.castLE hn (baseW6.eval u w)) w₄₃ =
        M.eval (Fin.castLE hn (baseW6.eval v w)) w₄₃
      rw [hu4, hv3]
      exact hw₄₃
  -- Step 4: Merge `(x, y)` with `isW6Chain x.1` and `¬ isW6Chain y.1`.
  have hmerge_chain_nonchain : ∀ x y : Fin n, isW6Chain x.1 → ¬ isW6Chain y.1 →
      ∃ w : List Bool, M.eval x w = M.eval y w := by
    intro x y hx hy
    have hy_cases : isW6Inv y.1 ∨ y.1 = 1 ∨ y.1 = 2 := by
      unfold isW6Chain at hy; unfold isW6Inv; omega
    have hpre : ∃ w₀ : List Bool, M.eval x w₀ = x ∧ isW6Inv (M.eval y w₀).1 := by
      rcases hy_cases with hinv | hy1 | hy2
      · exact ⟨[], rfl, hinv⟩
      · refine ⟨[true], ?_, ?_⟩
        · apply Fin.ext
          change ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step x true).1 = x.1
          rw [splicedFromNat_step_true_val]
          rcases hx with hx3 | hx6
          · rw [hx3]; simp [w6Beta]
          · have hnot : ¬ x.1 < 6 := by omega
            simp [hnot]
        · rw [Semiautomaton.eval_singleton]
          change isW6Inv ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step y true).1
          rw [splicedFromNat_step_true_val, hy1]; simp [w6Beta, isW6Inv]
      · refine ⟨[true], ?_, ?_⟩
        · apply Fin.ext
          change ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step x true).1 = x.1
          rw [splicedFromNat_step_true_val]
          rcases hx with hx3 | hx6
          · rw [hx3]; simp [w6Beta]
          · have hnot : ¬ x.1 < 6 := by omega
            simp [hnot]
        · rw [Semiautomaton.eval_singleton]
          change isW6Inv ((splicedFromNat 6 w6Alpha w6Beta 3 w6Alpha_lt w6Beta_lt _ n hn).step y true).1
          rw [splicedFromNat_step_true_val, hy2]; simp [w6Beta, isW6Inv]
    rcases hpre with ⟨w₀, hxw₀, hyw₀⟩
    let w₁ := List.replicate (w6TimeTo1 n x.1) false
    have hx1 : M.eval x w₁ = ⟨1, by omega⟩ := w6Spliced_chain_at_hit hn hx
    have hy1_inv : isW6Inv (M.eval (M.eval y w₀) w₁).1 := w6Spliced_inv_false hn _ hyw₀
    have hy1_bounds : (M.eval (M.eval y w₀) w₁).1 < 6 ∧ (M.eval (M.eval y w₀) w₁).1 ≠ 3 := by
      unfold isW6Inv at hy1_inv; omega
    rcases hmerge_base_non3 ⟨1, by omega⟩ (M.eval (M.eval y w₀) w₁)
      (by dsimp; omega) (by dsimp; omega) hy1_bounds.1 hy1_bounds.2 with ⟨w₂, hw₂⟩
    refine ⟨(w₀ ++ w₁) ++ w₂, ?_⟩
    rw [Semiautomaton.eval_append, Semiautomaton.eval_append,
      Semiautomaton.eval_append, Semiautomaton.eval_append, hxw₀, hx1, hw₂]
  -- Step 5: Arbitrary pair `(p, q)`.
  intro p q
  by_cases hp : isW6Chain p.1
  · by_cases hq : isW6Chain q.1
    · by_cases ht_eq : w6TimeTo1 n p.1 = w6TimeTo1 n q.1
      · refine ⟨List.replicate (w6TimeTo1 n p.1) false, ?_⟩
        rw [w6Spliced_chain_at_hit hn hp, ht_eq, w6Spliced_chain_at_hit hn hq]
      · by_cases hlt : w6TimeTo1 n p.1 < w6TimeTo1 n q.1
        · let w₁ := List.replicate (w6TimeTo1 n p.1) false
          have hp1 : M.eval p w₁ = ⟨1, by omega⟩ := w6Spliced_chain_at_hit hn hp
          have hq1 : isW6Chain (M.eval q w₁).1 := (w6Spliced_chain_before_hit hn _ hq hlt).1
          have h1_not : ¬ isW6Chain (⟨1, by omega⟩ : Fin n).1 := by unfold isW6Chain; dsimp; omega
          rcases hmerge_chain_nonchain (M.eval q w₁) ⟨1, by omega⟩ hq1 h1_not with ⟨w₂, hw₂⟩
          exact ⟨w₁ ++ w₂, by rw [Semiautomaton.eval_append, Semiautomaton.eval_append, hp1, hw₂.symm]⟩
        · have hlt' : w6TimeTo1 n q.1 < w6TimeTo1 n p.1 := by omega
          let w₁ := List.replicate (w6TimeTo1 n q.1) false
          have hq1 : M.eval q w₁ = ⟨1, by omega⟩ := w6Spliced_chain_at_hit hn hq
          have hp1 : isW6Chain (M.eval p w₁).1 := (w6Spliced_chain_before_hit hn _ hp hlt').1
          have h1_not : ¬ isW6Chain (⟨1, by omega⟩ : Fin n).1 := by unfold isW6Chain; dsimp; omega
          rcases hmerge_chain_nonchain (M.eval p w₁) ⟨1, by omega⟩ hp1 h1_not with ⟨w₂, hw₂⟩
          exact ⟨w₁ ++ w₂, by rw [Semiautomaton.eval_append, Semiautomaton.eval_append, hq1, hw₂]⟩
    · exact hmerge_chain_nonchain p q hp hq
  · by_cases hq : isW6Chain q.1
    · rcases hmerge_chain_nonchain q p hq hp with ⟨w, hw⟩
      exact ⟨w, hw.symm⟩
    · unfold isW6Chain at hp hq
      exact hmerge_base_non3 p q (by omega) (by omega) (by omega) (by omega)

private def w6BaseS0 : Finset (Fin 6) :=
  {⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}

private theorem baseW6_lower_dec :
    allWordsBelow 5 (fun w =>
      ((baseW6.evalSet w6BaseS0 w).card == w6BaseS0.card) &&
      decide (⟨3, by decide⟩ ∈ baseW6.evalSet w6BaseS0 w)) = true := by
  decide

theorem w6Spliced_corank_two_lower {n a : ℕ} (hn : 6 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 5) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = n - 2 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < 5 → ¬ M.AvoidsOrCompresses S A w := by
  have hS0_card : w6BaseS0.card = 4 := by decide
  have hlow := splicedFromNat_avoid_compress_lower w6Alpha_lt w6Beta_lt (q_star := 3) (by decide)
    w6BaseS0 (by rw [hS0_card]; decide) (by decide) baseW6_lower_dec hn ha1 (by omega)
  rcases hlow with ⟨hSc, hAc, hAne, hAS, hno⟩
  refine ⟨w6Spliced n hn, _, _, w6Spliced_stronglyConnected hn, w6Spliced_synchronizing hn,
    by rw [hSc, hS0_card]; omega, hAc, hAne, hAS, hno⟩

/-! ## Unified Tight Avoid-or-Compress Threshold Predicate and Main Theorems 2–5 -/

/-- `IsTightAvoidCompressThreshold n s a B` asserts that `B` is simultaneously:
1. A universal upper bound across ALL synchronizing `n`-state semiautomata over ANY alphabet
   `Sigma` and ALL `A ⊂ S ⊆ Fin n` with `|S| = s, |A| = a`; and
2. Attained by an explicit 2-letter (`Bool`) strongly connected synchronizing `n`-state
   semiautomaton on `Fin n`, which admits no avoid-or-compress word of length `< B` and admits
   one of exact length `B`. -/
def IsTightAvoidCompressThreshold (n s a B : ℕ) : Prop :=
  (∀ (Sigma : Type) (M : Semiautomaton (Fin n) Sigma), M.IsSynchronizing →
    ∀ S A : Finset (Fin n), S.card = s → A.card = a → A.Nonempty → A ⊂ S →
      ∃ w : List Sigma, w.length ≤ B ∧ M.AvoidsOrCompresses S A w) ∧
  (∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
    M.IsStronglyConnected ∧ M.IsSynchronizing ∧
    S.card = s ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
    (∀ w : List Bool, w.length < B → ¬ M.AvoidsOrCompresses S A w) ∧
    (∃ w : List Bool, w.length = B ∧ M.AvoidsOrCompresses S A w))

/-- Constructor upgrading a universal synchronizing upper bound `≤ B` plus a binary SC+Sync
lower-bound witness `< B` to `IsTightAvoidCompressThreshold n s a B`. -/
private theorem mk_tight_threshold {n s a B : ℕ}
    (hup : ∀ (Sigma : Type) (M : Semiautomaton (Fin n) Sigma), M.IsSynchronizing →
      ∀ S A : Finset (Fin n), S.card = s → A.card = a → A.Nonempty → A ⊂ S →
        ∃ w : List Sigma, w.length ≤ B ∧ M.AvoidsOrCompresses S A w)
    (hlow : ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = s ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < B → ¬ M.AvoidsOrCompresses S A w) :
    IsTightAvoidCompressThreshold n s a B := by
  refine ⟨hup, ?_⟩
  rcases hlow with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
  rcases hup Bool M hsy S A hSc hAc hAne hAS with ⟨w, hw_le, hw_av⟩
  have hw_eq : w.length = B := by
    by_contra hne
    exact hno w (lt_of_le_of_ne hw_le hne) hw_av
  exact ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno, ⟨w, hw_eq, hw_av⟩⟩

/-- Universal synchronizing upper bound `min (n - a) C(n - s + 2, 2)` specialized to `Fin n`. -/
private theorem fin_sync_upper {n s a B : ℕ}
    (hB : min (n - a) (Nat.choose (n - s + 2) 2) ≤ B) :
    ∀ (Sigma : Type) (M : Semiautomaton (Fin n) Sigma), M.IsSynchronizing →
      ∀ S A : Finset (Fin n), S.card = s → A.card = a → A.Nonempty → A ⊂ S →
        ∃ w : List Sigma, w.length ≤ B ∧ M.AvoidsOrCompresses S A w := by
  intro Sigma M hsy S A hSc hAc hAne hAS
  rcases M.sync_avoid_or_compress_combined_bound hsy hAne hAS with ⟨w, hlen, hav⟩
  rw [Fintype.card_fin, hSc, hAc] at hlen
  exact ⟨w, hlen.trans hB, hav⟩

/-- **Theorem 2(i) (Exact Corank-0 Threshold)**:
For all `n ≥ 2` and `1 ≤ a < n`, the tight avoid-or-compress threshold at `s = n` is `1`. -/
theorem theorem2_corank_zero_exact {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    IsTightAvoidCompressThreshold n n a 1 := by
  refine mk_tight_threshold (fin_sync_upper ?_) (cernyAut_corank_zero_lower hn ha1 han)
  rw [Nat.sub_self]
  have hc : Nat.choose 2 2 = 1 := by decide
  rw [hc]
  exact Nat.min_le_right _ _

/-- **Theorem 2(ii) (Exact Corank-1 Threshold)**:
For all `n ≥ 3` and `1 ≤ a ≤ n - 2`, the tight avoid-or-compress threshold at `s = n - 1`
is `min (n - a) 3`. -/
theorem theorem2_corank_one_exact {n a : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 2) :
    IsTightAvoidCompressThreshold n (n - 1) a (min (n - a) 3) := by
  refine mk_tight_threshold (fin_sync_upper ?_) (cernyAut_corank_one_lower hn ha1 ha_ub)
  have hk : n - (n - 1) + 2 = 3 := by omega
  rw [hk]
  have hc : Nat.choose 3 2 = 3 := by decide
  rw [hc]

/-- **Theorem 3 (Exact Corank-2 Threshold Across All `n ≥ 4` and `1 ≤ a ≤ n - 3`)**:
For all `n ≥ 4` and `1 ≤ a ≤ n - 3`, the tight avoid-or-compress threshold at `s = n - 2`
is `min (n - a) 6`. -/
theorem theorem3_corank_two_exact {n a : ℕ} (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 3) :
    IsTightAvoidCompressThreshold n (n - 2) a (min (n - a) 6) := by
  have hup := fin_sync_upper (n := n) (s := n - 2) (a := a) (B := min (n - a) 6) (by
    have hk : n - (n - 2) + 2 = 4 := by omega
    rw [hk]
    have hc : Nat.choose 4 2 = 6 := by decide
    rw [hc])
  refine mk_tight_threshold hup ?_
  by_cases h3 : n - a = 3
  · rcases gap_one_lower (n := n) (a := a) (by omega) ha1 (by omega)
      with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
    refine ⟨M, S, A, hsc, hsy, by omega, hAc, hAne, hAS, ?_⟩
    have hm : min (n - a) 6 = n - a := by omega
    rw [hm]; exact hno
  · by_cases h4 : n - a = 4
    · rcases gap_two_lower (n := n) (a := a) hn ha1 ha_ub
        with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
      refine ⟨M, S, A, hsc, hsy, by omega, hAc, hAne, hAS, ?_⟩
      have hm : min (n - a) 6 = n - a := by omega
      rw [hm]; exact hno
    · by_cases h5 : n - a = 5
      · rcases w6Spliced_corank_two_lower (n := n) (a := a) (by omega) ha1 (by omega)
          with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
        refine ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, ?_⟩
        have hm : min (n - a) 6 = 5 := by omega
        rw [hm]; exact hno
      · rcases w7Spliced_corank_two_lower (n := n) (a := a) (by omega) ha1 (by omega)
          with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
        refine ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, ?_⟩
        have hm : min (n - a) 6 = 6 := by omega
        rw [hm]; exact hno

/-- **Theorem 4(i) (`s = a + 1` Sharpness of `n - a`)**: -/
theorem theorem4_gap_one_exact {n a : ℕ} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 2) :
    IsTightAvoidCompressThreshold n (a + 1) a (n - a) :=
  mk_tight_threshold (fin_sync_upper (Nat.min_le_left _ _)) (gap_one_lower hn ha1 ha_ub)

/-- **Theorem 4(ii) (`s = a + 2` Sharpness of `n - a`)**: -/
theorem theorem4_gap_two_exact {n a : ℕ} (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 3) :
    IsTightAvoidCompressThreshold n (a + 2) a (n - a) :=
  mk_tight_threshold (fin_sync_upper (Nat.min_le_left _ _)) (gap_two_lower hn ha1 ha_ub)

/-- **Theorem 4(iii) (`s = a + 3` Sharpness of `n - a` Across All `n ≥ 6, 1 ≤ a ≤ n - 5`)**: -/
theorem theorem4_gap_three_exact {n a : ℕ} (_hn : 6 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 5) :
    IsTightAvoidCompressThreshold n (a + 3) a (n - a) := by
  refine mk_tight_threshold (fin_sync_upper (Nat.min_le_left _ _)) ?_
  by_cases hn5 : n = a + 5
  · rcases w6Spliced_corank_two_lower (n := n) (a := a) (by omega) ha1 (by omega)
      with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hno⟩
    refine ⟨M, S, A, hsc, hsy, by omega, hAc, hAne, hAS, ?_⟩
    have h5 : n - a = 5 := by omega
    rw [h5]; exact hno
  · exact funnelAut_gap_three_lower ha1 (by omega)

/-- **Theorem 5 (Complete Exact Classification for All `2 ≤ n ≤ 7`)**:
For every `2 ≤ n ≤ 7` and every `1 ≤ a < s ≤ n` (all `56` valid triples `(n, s, a)`),
the tight avoid-or-compress threshold in both synchronizing and strongly connected binary
synchronizing automata equals `min (n - a) (Nat.choose (n - s + 2) 2)`. -/
theorem theorem5_complete_classification_le_seven {n s a : ℕ}
    (hn2 : 2 ≤ n) (hn7 : n ≤ 7) (ha1 : 1 ≤ a) (has : a < s) (hsn : s ≤ n) :
    IsTightAvoidCompressThreshold n s a (min (n - a) (Nat.choose (n - s + 2) 2)) := by
  by_cases hc0 : s = n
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
      · have hns3 : 3 ≤ n - s := by omega
        have hchoose_ge : 10 ≤ Nat.choose (n - s + 2) 2 := by
          have hmono : Nat.choose 5 2 ≤ Nat.choose (n - s + 2) 2 :=
            Nat.choose_le_choose 2 (by omega)
          have hc5 : Nat.choose 5 2 = 10 := by decide
          omega
        have hmin : min (n - a) (Nat.choose (n - s + 2) 2) = n - a := by omega
        rw [hmin]
        by_cases hd1 : s = a + 1
        · rw [hd1]
          exact theorem4_gap_one_exact (by omega) ha1 (by omega)
        · by_cases hd2 : s = a + 2
          · rw [hd2]
            exact theorem4_gap_two_exact (by omega) ha1 (by omega)
          · have hd3 : s = a + 3 := by omega
            rw [hd3]
            exact theorem4_gap_three_exact (by omega) ha1 (by omega)

/-! ## Universal Thresholds Across General, Synchronizing, and Binary SC+Sync Automata -/

/-- `IsTightUniversalAvoidCompressThreshold n s a B` asserts `f_{sc,2}(n,s,a) = f_{sync}(n,s,a) =
f_{gen}(n,s,a) = B`: `B` is simultaneously a universal upper bound for ALL general `n`-state
automata satisfying `HasAvoidableState A`, a universal upper bound for ALL synchronizing `n`-state
automata, and tightly attained on an explicit 2-letter strongly connected synchronizing `n`-state
automaton. -/
def IsTightUniversalAvoidCompressThreshold (n s a B : ℕ) : Prop :=
  (∀ (Sigma : Type) (M : Semiautomaton (Fin n) Sigma),
    ∀ S A : Finset (Fin n), S.card = s → A.card = a → A.Nonempty → A ⊂ S →
      M.HasAvoidableState A →
      ∃ w : List Sigma, w.length ≤ B ∧ M.AvoidsOrCompresses S A w) ∧
  IsTightAvoidCompressThreshold n s a B

/-- Any triple attaining the subspace bound `n - a` in `IsTightAvoidCompressThreshold`
automatically satisfies `IsTightUniversalAvoidCompressThreshold` (`f_{gen} = f_{sync} = f_{sc,2}`). -/
theorem universal_of_tight_subspace {n s a : ℕ}
    (ht : IsTightAvoidCompressThreshold n s a (n - a)) :
    IsTightUniversalAvoidCompressThreshold n s a (n - a) := by
  refine ⟨?_, ht⟩
  intro Sigma M S A _ hAc hAne hAS hav
  rcases M.subspace_avoid_or_compress_bound hAne hAS hav with ⟨w, hlen, hw⟩
  rw [Fintype.card_fin, hAc] at hlen
  exact ⟨w, hlen, hw⟩

/-- **Theorem 2(i) (Universal Corank-0 Threshold Without Synchronizability)**:
`f_{sc,2}(n, n, a) = f_{sync}(n, n, a) = f_{gen}(n, n, a) = 1`. -/
theorem theorem2_corank_zero_universal_exact {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    IsTightUniversalAvoidCompressThreshold n n a 1 := by
  refine ⟨?_, theorem2_corank_zero_exact hn ha1 han⟩
  intro Sigma M S A hSc _ _ _ hav
  exact M.corank_zero_general_upper (by rw [Fintype.card_fin]; exact hSc) hav

/-- **Theorem 2(ii) (Universal Corank-1 Threshold Without Synchronizability)**:
`f_{sc,2}(n, n - 1, a) = f_{sync}(n, n - 1, a) = f_{gen}(n, n - 1, a) = min (n - a) 3`. -/
theorem theorem2_corank_one_universal_exact {n a : ℕ}
    (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 2) :
    IsTightUniversalAvoidCompressThreshold n (n - 1) a (min (n - a) 3) := by
  refine ⟨?_, theorem2_corank_one_exact hn ha1 ha_ub⟩
  intro Sigma M S A hSc hAc hAne hAS hav
  rcases M.corank_one_general_upper (by rw [Fintype.card_fin]; exact hn) hAne hAS
    (by rw [Fintype.card_fin]; exact hSc) hav with ⟨w, hlen, hw⟩
  rw [Fintype.card_fin, hAc] at hlen
  exact ⟨w, hlen, hw⟩

/-- **Theorem 3 (Universal Corank-2 Threshold Without Synchronizability)**:
For ALL `n ≥ 4` and ALL `1 ≤ a ≤ n - 3`, synchronizability is unnecessary at Corank 2 as well:
`f_{sc,2}(n, n - 2, a) = f_{sync}(n, n - 2, a) = f_{gen}(n, n - 2, a) = min (n - a) 6`. -/
theorem theorem3_corank_two_universal_exact {n a : ℕ}
    (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 3) :
    IsTightUniversalAvoidCompressThreshold n (n - 2) a (min (n - a) 6) := by
  refine ⟨?_, theorem3_corank_two_exact hn ha1 ha_ub⟩
  intro Sigma M S A hSc hAc hAne hAS hav
  rcases M.corank_two_general_upper (by rw [Fintype.card_fin]; exact hn) hAne hAS
    (by rw [Fintype.card_fin]; exact hSc) hav with ⟨w, hlen, hw⟩
  rw [Fintype.card_fin, hAc] at hlen
  exact ⟨w, hlen, hw⟩

end AvoidCompress

end
