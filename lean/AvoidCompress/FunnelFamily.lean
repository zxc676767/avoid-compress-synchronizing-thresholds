module

public import AvoidCompress.ExtremalFamilies

@[expose] public section

/-!
# The Funnel Automaton Family $\mathscr{F}_{n, s, a}$ (`s - a ≥ 2`, `n - s ≥ 2`)

We construct the two-letter Funnel Automaton `funnelAut n s a` on `Fin n` for all
`1 ≤ a`, `a + 2 ≤ s`, `s + 2 ≤ n`, prove that it is strongly connected and synchronizing
for ALL such `(n, s, a)`, and prove its exact avoid-or-compress lower bounds:
- **Gap `s - a = 2` (`s = a + 2`)**: achieves `n - a` for ALL `n ≥ a + 4` (yielding
  **Theorem 4(ii)**: `f_{sc,2}(n, a + 2, a) = n - a` for ALL `n ≥ 4` and `1 ≤ a ≤ n - 3`).
- **Gap `s - a = 3` (`s = a + 3`)**: achieves `n - a` for ALL `n ≥ a + 6` (`n - s ≥ 3`).
-/

namespace AvoidCompress

/-- The 2-letter Funnel Semiautomaton $\mathscr{F}_{n, s, a}$ on `Fin n`. -/
def funnelAut (n s a : ℕ) (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s) (hk2 : s + 2 ≤ n) :
    Semiautomaton (Fin n) Bool where
  step i b :=
    match b with
    | false =>
        ⟨if i.1 < a then i.1 + 1
         else if i.1 = a then s
         else if i.1 = a + 1 then 0
         else if i.1 < s then i.1 - 1
         else if i.1 + 1 < n then (if s = a + 2 then 0 else s - 2)
         else n - 1, by split_ifs <;> omega⟩
    | true =>
        ⟨if i.1 < s then i.1
         else if i.1 + 1 < n then i.1 + 1
         else s - 1, by split_ifs <;> omega⟩

@[simp]
theorem funnelAut_step_false_val {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s) (hk2 : s + 2 ≤ n)
    (i : Fin n) :
    ((funnelAut n s a ha1 hd2 hk2).step i false).1 =
      if i.1 < a then i.1 + 1
      else if i.1 = a then s
      else if i.1 = a + 1 then 0
      else if i.1 < s then i.1 - 1
      else if i.1 + 1 < n then (if s = a + 2 then 0 else s - 2)
      else n - 1 := rfl

@[simp]
theorem funnelAut_step_true_val {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s) (hk2 : s + 2 ≤ n)
    (i : Fin n) :
    ((funnelAut n s a ha1 hd2 hk2).step i true).1 =
      if i.1 < s then i.1
      else if i.1 + 1 < n then i.1 + 1
      else s - 1 := rfl

theorem funnelAut_eval_rep_false_top {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s) (hk2 : s + 2 ≤ n)
    (t : ℕ) :
    (funnelAut n s a ha1 hd2 hk2).eval ⟨n - 1, by omega⟩ (List.replicate t false) =
      ⟨n - 1, by omega⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Semiautomaton.eval_replicate_succ', ih]
      apply Fin.ext
      rw [funnelAut_step_false_val]
      dsimp
      split_ifs <;> omega

theorem funnelAut_eval_rep_true_fix {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s) (hk2 : s + 2 ≤ n)
    {i : Fin n} (hi : i.1 < s) (t : ℕ) :
    (funnelAut n s a ha1 hd2 hk2).eval i (List.replicate t true) = i := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Semiautomaton.eval_replicate_succ', ih]
      apply Fin.ext
      rw [funnelAut_step_true_val]
      simp [hi]

theorem funnelAut_eval_rep_true_chain {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s) (hk2 : s + 2 ≤ n)
    {i t : ℕ} (his : s ≤ i) (hit : i + t < n) :
    ((funnelAut n s a ha1 hd2 hk2).eval ⟨i, by omega⟩ (List.replicate t true)).1 = i + t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Semiautomaton.eval_replicate_succ', funnelAut_step_true_val, ih (by omega)]
      split_ifs <;> omega

theorem funnelAut_eval_rep_true_collapse {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) {i : Fin n} (his : s ≤ i.1) :
    (funnelAut n s a ha1 hd2 hk2).eval i (List.replicate (n - s) true) = ⟨s - 1, by omega⟩ := by
  let M := funnelAut n s a ha1 hd2 hk2
  have hi_lt : i.1 < n := i.2
  have hsplit : List.replicate (n - s) true =
      (List.replicate (n - 1 - i.1) true ++ [true]) ++ List.replicate (i.1 - s) true := by
    rw [← List.replicate_succ', ← List.replicate_add]
    congr 1
    omega
  rw [hsplit, Semiautomaton.eval_append, Semiautomaton.eval_append]
  have h1 : M.eval i (List.replicate (n - 1 - i.1) true) = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    have hc := funnelAut_eval_rep_true_chain ha1 hd2 hk2 (i := i.1) (t := n - 1 - i.1)
      his (by omega)
    dsimp [M] at hc ⊢
    omega
  rw [h1, Semiautomaton.eval_singleton]
  have h2 : M.step ⟨n - 1, by omega⟩ true = ⟨s - 1, by omega⟩ := by
    apply Fin.ext
    rw [funnelAut_step_true_val]
    dsimp
    split_ifs <;> omega
  rw [h2]
  exact funnelAut_eval_rep_true_fix ha1 hd2 hk2 (by dsimp; omega) (i.1 - s)

/-- Exact hitting time to state `s` under `false` (`α`) from `i ∈ {0, ..., s - 1}`. -/
def funnelHitTime (a i : ℕ) : ℕ :=
  if i ≤ a then a + 1 - i else i + 1

private theorem funnelHitTime_bounds {s a i : ℕ} (hd2 : a + 2 ≤ s) (his : i < s) :
    1 ≤ funnelHitTime a i ∧ funnelHitTime a i ≤ s := by
  unfold funnelHitTime
  split_ifs <;> omega

private theorem funnelHitTime_inj {a i j : ℕ} (heq : funnelHitTime a i = funnelHitTime a j) :
    i = j := by
  unfold funnelHitTime at heq
  split_ifs at heq <;> omega

private theorem funnelAut_false_step_hitTime {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) {i : Fin n} (his : i.1 < s) :
    if i.1 = a then ((funnelAut n s a ha1 hd2 hk2).step i false).1 = s
    else ((funnelAut n s a ha1 hd2 hk2).step i false).1 < s ∧
      funnelHitTime a ((funnelAut n s a ha1 hd2 hk2).step i false).1 =
        funnelHitTime a i.1 - 1 := by
  by_cases hia : i.1 = a
  · simp [hia, funnelAut_step_false_val]
  · simp only [hia, ↓reduceIte, funnelAut_step_false_val, funnelHitTime]
    split_ifs <;> omega

private theorem funnelAut_eval_rep_false_before_hit {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) :
    ∀ (t : ℕ) {i : Fin n}, i.1 < s → t < funnelHitTime a i.1 →
      ((funnelAut n s a ha1 hd2 hk2).eval i (List.replicate t false)).1 < s ∧
      funnelHitTime a ((funnelAut n s a ha1 hd2 hk2).eval i (List.replicate t false)).1 =
        funnelHitTime a i.1 - t
  | 0, _, his, _ => ⟨his, by simp⟩
  | t + 1, i, his, ht => by
      rw [Semiautomaton.eval_replicate_succ]
      have hia : i.1 ≠ a := by
        intro h
        rw [h] at ht
        unfold funnelHitTime at ht
        split_ifs at ht <;> omega
      have hstep := funnelAut_false_step_hitTime ha1 hd2 hk2 his
      simp only [hia, ↓reduceIte] at hstep
      rcases funnelAut_eval_rep_false_before_hit ha1 hd2 hk2 t hstep.1 (by omega) with ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

private theorem funnelAut_eval_rep_false_at_hit {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) {i : Fin n} (his : i.1 < s) :
    (funnelAut n s a ha1 hd2 hk2).eval i (List.replicate (funnelHitTime a i.1) false) =
      ⟨s, by omega⟩ := by
  have hb := funnelHitTime_bounds hd2 his
  have hsplit : funnelHitTime a i.1 = (funnelHitTime a i.1 - 1) + 1 := by omega
  rw [hsplit, Semiautomaton.eval_replicate_succ']
  rcases funnelAut_eval_rep_false_before_hit ha1 hd2 hk2 (funnelHitTime a i.1 - 1) his (by omega)
    with ⟨_, h2⟩
  have heq_a : ((funnelAut n s a ha1 hd2 hk2).eval i
      (List.replicate (funnelHitTime a i.1 - 1) false)).1 = a := by
    apply funnelHitTime_inj (a := a)
    have hha : funnelHitTime a a = 1 := by unfold funnelHitTime; simp
    omega
  apply Fin.ext
  rw [funnelAut_step_false_val, heq_a]
  dsimp
  split_ifs <;> omega

theorem funnelAut_stronglyConnected {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) :
    (funnelAut n s a ha1 hd2 hk2).IsStronglyConnected := by
  let M := funnelAut n s a ha1 hd2 hk2
  have h_to_s : ∀ p : Fin n, ∃ w₁ : List Bool, M.eval p w₁ = ⟨s, by omega⟩ := by
    intro p
    let p' := M.eval p (List.replicate (n - s) true)
    have hp'_lt : p'.1 < s := by
      by_cases hps : p.1 < s
      · dsimp [p', M]; rw [funnelAut_eval_rep_true_fix ha1 hd2 hk2 hps]; exact hps
      · dsimp [p', M]; rw [funnelAut_eval_rep_true_collapse ha1 hd2 hk2 (by omega)]; dsimp; omega
    refine ⟨List.replicate (n - s) true ++ List.replicate (funnelHitTime a p'.1) false, ?_⟩
    rw [Semiautomaton.eval_append]
    exact funnelAut_eval_rep_false_at_hit ha1 hd2 hk2 hp'_lt
  have h_from_s : ∀ q : Fin n, ∃ w₂ : List Bool, M.eval ⟨s, by omega⟩ w₂ = q := by
    intro q
    by_cases hqs : s ≤ q.1
    · refine ⟨List.replicate (q.1 - s) true, Fin.ext ?_⟩
      have hc := funnelAut_eval_rep_true_chain ha1 hd2 hk2 (i := s) (t := q.1 - s)
        (le_refl s) (by omega)
      dsimp [M] at hc ⊢
      omega
    · have hq_lt : q.1 < s := by omega
      have hb_q := funnelHitTime_bounds hd2 hq_lt
      have hs1_hit : funnelHitTime a (s - 1) = s := by
        unfold funnelHitTime; split_ifs <;> omega
      let t := s - funnelHitTime a q.1
      refine ⟨List.replicate (n - s) true ++ List.replicate t false, ?_⟩
      rw [Semiautomaton.eval_append]
      have hc : M.eval ⟨s, by omega⟩ (List.replicate (n - s) true) = ⟨s - 1, by omega⟩ :=
        funnelAut_eval_rep_true_collapse ha1 hd2 hk2 (by dsimp; omega)
      rw [hc]
      rcases funnelAut_eval_rep_false_before_hit ha1 hd2 hk2 t (i := ⟨s - 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega) with ⟨_, hhit⟩
      dsimp at hhit
      rw [hs1_hit] at hhit
      apply Fin.ext
      apply funnelHitTime_inj (a := a)
      dsimp [M]
      omega
  intro p q
  rcases h_to_s p with ⟨w₁, hw₁⟩
  rcases h_from_s q with ⟨w₂, hw₂⟩
  exact ⟨w₁ ++ w₂, by rw [Semiautomaton.eval_append, hw₁, hw₂]⟩

theorem funnelAut_synchronizing {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) :
    (funnelAut n s a ha1 hd2 hk2).IsSynchronizing := by
  let M := funnelAut n s a ha1 hd2 hk2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Semiautomaton.isSynchronizing_iff_pairsSynchronizable]
  have hmerge_ordered : ∀ u v : Fin n, u.1 < s → v.1 < s →
      funnelHitTime a u.1 < funnelHitTime a v.1 →
      ∃ w : List Bool, M.eval u w = M.eval v w := by
    intro u v hu hv hlt
    let t₁ := funnelHitTime a u.1
    have hu1 : M.eval u (List.replicate t₁ false) = ⟨s, by omega⟩ :=
      funnelAut_eval_rep_false_at_hit ha1 hd2 hk2 hu
    let v₁ := M.eval v (List.replicate t₁ false)
    have hv₁_lt : v₁.1 < s :=
      (funnelAut_eval_rep_false_before_hit ha1 hd2 hk2 t₁ hv hlt).1
    let w₂ := List.replicate (n - 1 - s) true
    have hu2 : M.eval ⟨s, by omega⟩ w₂ = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      have hc := funnelAut_eval_rep_true_chain ha1 hd2 hk2 (i := s) (t := n - 1 - s)
        (le_refl s) (by omega)
      dsimp [M, w₂] at hc ⊢
      omega
    have hv2 : M.eval v₁ w₂ = v₁ :=
      funnelAut_eval_rep_true_fix ha1 hd2 hk2 hv₁_lt (n - 1 - s)
    let w₃ := List.replicate (funnelHitTime a v₁.1) false
    have hu3 : M.eval ⟨n - 1, by omega⟩ w₃ = ⟨n - 1, by omega⟩ :=
      funnelAut_eval_rep_false_top ha1 hd2 hk2 _
    have hv3 : M.eval v₁ w₃ = ⟨s, by omega⟩ :=
      funnelAut_eval_rep_false_at_hit ha1 hd2 hk2 hv₁_lt
    let w₄ := List.replicate (n - s) true
    have hu4 : M.eval ⟨n - 1, by omega⟩ w₄ = ⟨s - 1, by omega⟩ :=
      funnelAut_eval_rep_true_collapse ha1 hd2 hk2 (by dsimp; omega)
    have hv4 : M.eval ⟨s, by omega⟩ w₄ = ⟨s - 1, by omega⟩ :=
      funnelAut_eval_rep_true_collapse ha1 hd2 hk2 (by dsimp; omega)
    refine ⟨((List.replicate t₁ false ++ w₂) ++ w₃) ++ w₄, ?_⟩
    rw [Semiautomaton.eval_append, Semiautomaton.eval_append, Semiautomaton.eval_append,
      hu1, hu2, hu3, hu4,
      Semiautomaton.eval_append, Semiautomaton.eval_append, Semiautomaton.eval_append]
    change ⟨s - 1, by omega⟩ = M.eval (M.eval (M.eval v₁ w₂) w₃) w₄
    rw [hv2, hv3, hv4]
  intro p q
  let w₀ := List.replicate (n - s) true
  let p₀ := M.eval p w₀
  let q₀ := M.eval q w₀
  have hp₀ : p₀.1 < s := by
    by_cases h : p.1 < s
    · dsimp [p₀, w₀, M]; rw [funnelAut_eval_rep_true_fix ha1 hd2 hk2 h]; exact h
    · dsimp [p₀, w₀, M]; rw [funnelAut_eval_rep_true_collapse ha1 hd2 hk2 (by omega)]; dsimp; omega
  have hq₀ : q₀.1 < s := by
    by_cases h : q.1 < s
    · dsimp [q₀, w₀, M]; rw [funnelAut_eval_rep_true_fix ha1 hd2 hk2 h]; exact h
    · dsimp [q₀, w₀, M]; rw [funnelAut_eval_rep_true_collapse ha1 hd2 hk2 (by omega)]; dsimp; omega
  by_cases heq : p₀ = q₀
  · exact ⟨w₀, heq⟩
  · have hhit_ne : funnelHitTime a p₀.1 ≠ funnelHitTime a q₀.1 := by
      intro hh
      exact heq (Fin.ext (funnelHitTime_inj hh))
    by_cases hlt : funnelHitTime a p₀.1 < funnelHitTime a q₀.1
    · rcases hmerge_ordered p₀ q₀ hp₀ hq₀ hlt with ⟨w₁, hw₁⟩
      exact ⟨w₀ ++ w₁, by rw [Semiautomaton.eval_append, Semiautomaton.eval_append]; exact hw₁⟩
    · rcases hmerge_ordered q₀ p₀ hq₀ hp₀ (by omega) with ⟨w₁, hw₁⟩
      exact ⟨w₀ ++ w₁, by rw [Semiautomaton.eval_append, Semiautomaton.eval_append]; exact hw₁.symm⟩

/-! ## Shared Subset Action Helpers for `funnelAut` on `A = {1, ..., a}` -/

private def funnelCoreA (n a : ℕ) (ha : a + 1 ≤ n) : Finset (Fin n) :=
  finIco n 1 (a + 1) ha

private theorem card_funnelCoreA {n a : ℕ} (ha : a + 1 ≤ n) :
    (funnelCoreA n a ha).card = a := by
  unfold funnelCoreA
  rw [card_finIco (by omega) ha]
  omega

private theorem funnelAut_core0A_false {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) :
    (funnelAut n s a ha1 hd2 hk2).evalSet
      (insert ⟨0, by omega⟩ (funnelCoreA n a (by omega))) [false] =
      insert ⟨s, by omega⟩ (funnelCoreA n a (by omega)) := by
  ext x
  simp only [Semiautomaton.mem_evalSet, Semiautomaton.eval_singleton, Finset.mem_insert,
    funnelCoreA, mem_finIco]
  constructor
  · rintro ⟨q, rfl | hqA, rfl⟩
    · right
      rw [funnelAut_step_false_val]
      dsimp
      split_ifs <;> omega
    · by_cases hqa : q.1 = a
      · left
        apply Fin.ext
        rw [funnelAut_step_false_val]
        dsimp
        split_ifs <;> omega
      · right
        rw [funnelAut_step_false_val]
        split_ifs <;> omega
  · rintro (rfl | hxA)
    · refine ⟨⟨a, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, Fin.ext ?_⟩
      rw [funnelAut_step_false_val]; dsimp; split_ifs <;> omega
    · by_cases hx1 : x.1 = 1
      · refine ⟨⟨0, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
        rw [funnelAut_step_false_val]; dsimp; split_ifs <;> omega
      · refine ⟨⟨x.1 - 1, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, Fin.ext ?_⟩
        rw [funnelAut_step_false_val]; dsimp; split_ifs <;> omega

private theorem funnelAut_core0A_true {n s a : ℕ} (ha1 : 1 ≤ a) (hd2 : a + 2 ≤ s)
    (hk2 : s + 2 ≤ n) :
    (funnelAut n s a ha1 hd2 hk2).evalSet
      (insert ⟨0, by omega⟩ (funnelCoreA n a (by omega))) [true] =
      insert ⟨0, by omega⟩ (funnelCoreA n a (by omega)) := by
  ext x
  simp only [Semiautomaton.mem_evalSet, Semiautomaton.eval_singleton, Finset.mem_insert,
    funnelCoreA, mem_finIco]
  constructor
  · rintro ⟨q, rfl | hqA, rfl⟩
    · left; apply Fin.ext; rw [funnelAut_step_true_val]; dsimp; split_ifs <;> omega
    · right; rw [funnelAut_step_true_val]; split_ifs <;> omega
  · rintro (rfl | hxA)
    · refine ⟨⟨0, by omega⟩, Or.inl rfl, Fin.ext ?_⟩
      rw [funnelAut_step_true_val]; dsimp; split_ifs <;> omega
    · refine ⟨x, Or.inr hxA, Fin.ext ?_⟩
      rw [funnelAut_step_true_val]; split_ifs <;> omega

private theorem insert_two_card_coreA {n a : ℕ} (ha : a + 1 ≤ n) (u v : Fin n)
    (hu : u.1 = 0 ∨ a + 1 ≤ u.1) (hv : v.1 = 0 ∨ a + 1 ≤ v.1) (huv : u.1 ≠ v.1) :
    (insert u (insert v (funnelCoreA n a ha))).card = a + 2 := by
  have hvA : v ∉ funnelCoreA n a ha := by
    rw [funnelCoreA, mem_finIco]; omega
  have huA : u ∉ insert v (funnelCoreA n a ha) := by
    rw [Finset.mem_insert, Fin.ext_iff, funnelCoreA, mem_finIco]; omega
  rw [Finset.card_insert_of_notMem huA, Finset.card_insert_of_notMem hvA, card_funnelCoreA]

private theorem insert_three_card_coreA {n a : ℕ} (ha : a + 1 ≤ n) (u v w : Fin n)
    (hu : u.1 = 0 ∨ a + 1 ≤ u.1) (hv : v.1 = 0 ∨ a + 1 ≤ v.1) (hw : w.1 = 0 ∨ a + 1 ≤ w.1)
    (huv : u.1 ≠ v.1) (huw : u.1 ≠ w.1) (hvw : v.1 ≠ w.1) :
    (insert u (insert v (insert w (funnelCoreA n a ha)))).card = a + 3 := by
  have hwA : w ∉ funnelCoreA n a ha := by
    rw [funnelCoreA, mem_finIco]; omega
  have hvA : v ∉ insert w (funnelCoreA n a ha) := by
    rw [Finset.mem_insert, Fin.ext_iff, funnelCoreA, mem_finIco]; omega
  have huA : u ∉ insert v (insert w (funnelCoreA n a ha)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Fin.ext_iff, Fin.ext_iff, funnelCoreA, mem_finIco]
    omega
  rw [Finset.card_insert_of_notMem huA, Finset.card_insert_of_notMem hvA,
    Finset.card_insert_of_notMem hwA, card_funnelCoreA]

/-! ## Exact `n - a` Lower Bound for Gap `d = 2` (`s = a + 2`, `n ≥ a + 4`) -/

private def fSet2Chain (n a j : ℕ) (h : a + 1 + j < n) : Finset (Fin n) :=
  insert ⟨a + 1 + j, h⟩ (insert ⟨0, by omega⟩ (funnelCoreA n a (by omega)))

private def fSet2Top (n a : ℕ) (hn : a + 4 ≤ n) : Finset (Fin n) :=
  insert ⟨n - 1, by omega⟩ (insert ⟨a + 2, by omega⟩ (funnelCoreA n a (by omega)))

private theorem finset_insert_insert_comm {α : Type*} [DecidableEq α] (x y : α) (T : Finset α) :
    insert x (insert y T) = insert y (insert x T) := by
  ext q; simp [or_left_comm]

theorem funnelAut_gap_two_lower {n a : ℕ} (ha1 : 1 ≤ a) (hn : a + 4 ≤ n) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = a + 2 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < n - a → ¬ M.AvoidsOrCompresses S A w := by
  let s := a + 2
  let k := n - s
  have hd2 : a + 2 ≤ s := le_refl _
  have hk2 : s + 2 ≤ n := by omega
  let M := funnelAut n s a ha1 hd2 hk2
  let A := funnelCoreA n a (by omega)
  let S := fSet2Chain n a 0 (by omega)
  have hScard : S.card = a + 2 :=
    insert_two_card_coreA (by omega) _ _ (Or.inr (by dsimp; omega)) (Or.inl rfl) (by dsimp; omega)
  have hAcard : A.card = a := card_funnelCoreA (by omega)
  have hA_sub_chain : ∀ (j : ℕ) (h : a + 1 + j < n), A ⊆ fSet2Chain n a j h := by
    intro j h
    exact (Finset.subset_insert _ A).trans (Finset.subset_insert _ _)
  have hAS : A ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hA_sub_chain 0 (by omega), ?_⟩
    intro heq
    have hc := congr_arg Finset.card heq
    omega
  -- One-step action from `fSet2Chain n a j` (`j ≤ k`):
  have hstep_chain : ∀ (j : ℕ) (hj : j ≤ k) (b : Bool),
      (∃ (j' : ℕ) (_ : j' ≤ k), j' ≤ j + 1 ∧
        M.evalSet (fSet2Chain n a j (by omega)) [b] = fSet2Chain n a j' (by omega)) ∨
      (j = k ∧ M.evalSet (fSet2Chain n a j (by omega)) [b] = fSet2Top n a hn) := by
    intro j hj b
    have himg : M.evalSet (fSet2Chain n a j (by omega)) [b] =
        insert (M.step ⟨a + 1 + j, by omega⟩ b) (M.evalSet (insert ⟨0, by omega⟩ A) [b]) := by
      simp [fSet2Chain, Semiautomaton.evalSet, A]
    cases b
    · by_cases hjk : j < k
      · left
        refine ⟨1, by omega, by omega, ?_⟩
        rw [himg, funnelAut_core0A_false ha1 hd2 hk2]
        have hsj : M.step ⟨a + 1 + j, by omega⟩ false = ⟨0, by omega⟩ := by
          apply Fin.ext; rw [funnelAut_step_false_val]; dsimp [s]; split_ifs <;> omega
        rw [hsj]
        unfold fSet2Chain
        have h12 : (⟨a + 1 + 1, by omega⟩ : Fin n) = ⟨s, by omega⟩ := Fin.ext (by dsimp [s])
        rw [h12, finset_insert_insert_comm]
      · right
        have hjk_eq : j = k := by omega
        refine ⟨hjk_eq, ?_⟩
        rw [himg, funnelAut_core0A_false ha1 hd2 hk2]
        have hsj : M.step ⟨a + 1 + j, by omega⟩ false = ⟨n - 1, by omega⟩ := by
          apply Fin.ext; rw [funnelAut_step_false_val]; dsimp [s]; split_ifs <;> omega
        rw [hsj]
        rfl
    · left
      by_cases hj0 : j = 0
      · refine ⟨0, by omega, by omega, ?_⟩
        rw [himg, funnelAut_core0A_true ha1 hd2 hk2]
        have hsj : M.step ⟨a + 1 + j, by omega⟩ true = ⟨a + 1 + 0, by omega⟩ := by
          apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
        rw [hsj]; rfl
      · by_cases hjk : j < k
        · refine ⟨j + 1, by omega, by omega, ?_⟩
          rw [himg, funnelAut_core0A_true ha1 hd2 hk2]
          have hsj : M.step ⟨a + 1 + j, by omega⟩ true = ⟨a + 1 + (j + 1), by omega⟩ := by
            apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
          rw [hsj]; rfl
        · refine ⟨0, by omega, by omega, ?_⟩
          rw [himg, funnelAut_core0A_true ha1 hd2 hk2]
          have hsj : M.step ⟨a + 1 + j, by omega⟩ true = ⟨a + 1 + 0, by omega⟩ := by
            apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
          rw [hsj]; rfl
  have hreach_k : ∀ w : List Bool, w.length ≤ k →
      ∃ (j : ℕ) (_ : j ≤ k), j ≤ w.length ∧
        M.evalSet S w = fSet2Chain n a j (by omega) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        intro _; exact ⟨0, by omega, le_refl 0, by simp [S]⟩
    | append_singleton u b ih =>
        intro hlen
        simp only [List.length_append, List.length_singleton] at hlen
        rcases ih (by omega) with ⟨j, hj, hj_le, hEq⟩
        rw [Semiautomaton.evalSet_append, hEq]
        rcases hstep_chain j hj b with ⟨j', hj', hj'_le, hEq'⟩ | ⟨hjk_eq, _⟩
        · exact ⟨j', hj', by simp; omega, hEq'⟩
        · omega
  refine ⟨M, S, A, funnelAut_stronglyConnected ha1 hd2 hk2,
    funnelAut_synchronizing ha1 hd2 hk2, hScard, hAcard,
    nonempty_finIco (by omega) (by omega), hAS, ?_⟩
  intro w hw hav
  unfold Semiautomaton.AvoidsOrCompresses at hav
  by_cases hwk : w.length ≤ k
  · rcases hreach_k w hwk with ⟨j, _, _, hEq⟩
    rw [hEq] at hav
    have hcard_j : (fSet2Chain n a j (by omega)).card = a + 2 :=
      insert_two_card_coreA (by omega) _ _ (Or.inr (by dsimp; omega)) (Or.inl rfl) (by dsimp; omega)
    rcases hav with h1 | h2
    · exact h1 (hA_sub_chain j (by omega))
    · rw [hcard_j, hScard] at h2; omega
  · have hw_eq : w.length = k + 1 := by omega
    have hne : w ≠ [] := by intro h; simp [h] at hw_eq
    rcases List.exists_cons_of_ne_nil (l := w.reverse) (by simpa using hne) with ⟨b, u_rev, hrev⟩
    have hw_split : w = u_rev.reverse ++ [b] := by
      have h1 := congr_arg List.reverse hrev; simpa using h1
    rw [hw_split] at hw_eq hav
    simp only [List.length_append, List.length_singleton] at hw_eq
    rcases hreach_k u_rev.reverse (by omega) with ⟨j, hj, _, hEq⟩
    rw [Semiautomaton.evalSet_append, hEq] at hav
    rcases hstep_chain j hj b with ⟨j', _, _, hEq'⟩ | ⟨_, hEqTop⟩
    · rw [hEq'] at hav
      have hcard_j' : (fSet2Chain n a j' (by omega)).card = a + 2 :=
        insert_two_card_coreA (by omega) _ _ (Or.inr (by dsimp; omega)) (Or.inl rfl)
          (by dsimp; omega)
      rcases hav with h1 | h2
      · exact h1 (hA_sub_chain j' (by omega))
      · rw [hcard_j', hScard] at h2; omega
    · rw [hEqTop] at hav
      have hcard_top : (fSet2Top n a hn).card = a + 2 :=
        insert_two_card_coreA (by omega) _ _ (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega))
          (by dsimp; omega)
      have hsub_top : A ⊆ fSet2Top n a hn :=
        (Finset.subset_insert _ A).trans (Finset.subset_insert _ _)
      rcases hav with h1 | h2
      · exact h1 hsub_top
      · rw [hcard_top, hScard] at h2; omega

/-- **Theorem 4(ii) (`s = a + 2` Sharpness of `n - a` Across All `n ≥ 4, 1 ≤ a ≤ n - 3`)**: -/
theorem gap_two_lower {n a : ℕ} (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha_ub : a ≤ n - 3) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = a + 2 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < n - a → ¬ M.AvoidsOrCompresses S A w := by
  by_cases hn_eq : n = a + 3
  · rcases cernyAut_corank_one_lower (n := n) (a := a) (by omega) ha1 (by omega)
      with ⟨M, S, A, hsc, hsy, hSc, hAc, hAne, hAS, hlow⟩
    refine ⟨M, S, A, hsc, hsy, by omega, hAc, hAne, hAS, ?_⟩
    have hmin : min (n - a) 3 = n - a := by omega
    rw [hmin] at hlow
    exact hlow
  · exact funnelAut_gap_two_lower ha1 (by omega)

/-! ## Exact `n - a` Lower Bound for Gap `d = 3` (`s = a + 3`, `n ≥ a + 6`) -/

private def fSet3Chain (n a j : ℕ) (h : a + 2 + j < n) : Finset (Fin n) :=
  insert ⟨a + 1, by omega⟩ (insert ⟨a + 2 + j, h⟩ (insert ⟨0, by omega⟩
    (funnelCoreA n a (by omega))))

private def fSet3Top (n a : ℕ) (hn : a + 6 ≤ n) : Finset (Fin n) :=
  insert ⟨a + 3, by omega⟩ (insert ⟨n - 1, by omega⟩ (insert ⟨0, by omega⟩
    (funnelCoreA n a (by omega))))

private def fSet3U1 (n a : ℕ) (hn : a + 6 ≤ n) : Finset (Fin n) :=
  insert ⟨a + 1, by omega⟩ (insert ⟨n - 1, by omega⟩ (insert ⟨a + 3, by omega⟩
    (funnelCoreA n a (by omega))))

private def fSet3U2 (n a : ℕ) (hn : a + 6 ≤ n) : Finset (Fin n) :=
  insert ⟨a + 4, by omega⟩ (insert ⟨a + 2, by omega⟩ (insert ⟨0, by omega⟩
    (funnelCoreA n a (by omega))))

theorem funnelAut_gap_three_lower {n a : ℕ} (ha1 : 1 ≤ a) (hn : a + 6 ≤ n) :
    ∃ (M : Semiautomaton (Fin n) Bool) (S A : Finset (Fin n)),
      M.IsStronglyConnected ∧ M.IsSynchronizing ∧
      S.card = a + 3 ∧ A.card = a ∧ A.Nonempty ∧ A ⊂ S ∧
      ∀ w : List Bool, w.length < n - a → ¬ M.AvoidsOrCompresses S A w := by
  let s := a + 3
  let k := n - s
  have hd2 : a + 2 ≤ s := by omega
  have hk2 : s + 2 ≤ n := by omega
  let M := funnelAut n s a ha1 hd2 hk2
  let A := funnelCoreA n a (by omega)
  let S := fSet3Chain n a 0 (by omega)
  have hchain_card : ∀ (j : ℕ) (h : a + 2 + j < n), (fSet3Chain n a j h).card = a + 3 := by
    intro j _
    exact insert_three_card_coreA (by omega) _ _ _
      (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega)) (Or.inl rfl)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have htop_card : (fSet3Top n a hn).card = a + 3 :=
    insert_three_card_coreA (by omega) _ _ _
      (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega)) (Or.inl rfl)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hU1_card : (fSet3U1 n a hn).card = a + 3 :=
    insert_three_card_coreA (by omega) _ _ _
      (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega))
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hU2_card : (fSet3U2 n a hn).card = a + 3 :=
    insert_three_card_coreA (by omega) _ _ _
      (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega)) (Or.inl rfl)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hScard : S.card = a + 3 := hchain_card 0 (by omega)
  have hAcard : A.card = a := card_funnelCoreA (by omega)
  have hsub3 : ∀ x y z : Fin n, A ⊆ insert x (insert y (insert z A)) := by
    intro x y z
    exact ((Finset.subset_insert z A).trans (Finset.subset_insert y _)).trans
      (Finset.subset_insert x _)
  have hAS : A ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub3 _ _ _, ?_⟩
    intro heq
    have hc := congr_arg Finset.card heq
    omega
  -- Helper: `evalSet (insert x (insert y T)) [b] = insert (step x b) (insert (step y b) (evalSet T [b]))`
  have heval_ins2 : ∀ (x y : Fin n) (T : Finset (Fin n)) (b : Bool),
      M.evalSet (insert x (insert y T)) [b] =
        insert (M.step x b) (insert (M.step y b) (M.evalSet T [b])) := by
    intro x y T b
    simp [Semiautomaton.evalSet]
  have hstep_chain : ∀ (j : ℕ) (hj : j ≤ k) (b : Bool),
      (∃ (j' : ℕ) (_ : j' ≤ k), j' ≤ j + 1 ∧
        M.evalSet (fSet3Chain n a j (by omega)) [b] = fSet3Chain n a j' (by omega)) ∨
      (j = k ∧ M.evalSet (fSet3Chain n a j (by omega)) [b] = fSet3Top n a hn) := by
    intro j hj b
    have himg : M.evalSet (fSet3Chain n a j (by omega)) [b] =
        insert (M.step ⟨a + 1, by omega⟩ b)
          (insert (M.step ⟨a + 2 + j, by omega⟩ b) (M.evalSet (insert ⟨0, by omega⟩ A) [b])) := by
      unfold fSet3Chain; exact heval_ins2 _ _ _ _
    cases b
    · have hs_a1 : M.step ⟨a + 1, by omega⟩ false = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [funnelAut_step_false_val]; dsimp; split_ifs <;> omega
      by_cases hjk : j < k
      · left
        refine ⟨1, by omega, by omega, ?_⟩
        rw [himg, funnelAut_core0A_false ha1 hd2 hk2, hs_a1]
        have hsj : M.step ⟨a + 2 + j, by omega⟩ false = ⟨a + 1, by omega⟩ := by
          apply Fin.ext; rw [funnelAut_step_false_val]; dsimp [s]; split_ifs <;> omega
        rw [hsj]
        have hs_eq : (⟨s, by omega⟩ : Fin n) = ⟨a + 2 + 1, by omega⟩ := Fin.ext (by dsimp [s])
        rw [hs_eq]
        unfold fSet3Chain
        rw [finset_insert_insert_comm (⟨0, by omega⟩ : Fin n) (⟨a + 1, by omega⟩ : Fin n),
          finset_insert_insert_comm (⟨0, by omega⟩ : Fin n) (⟨a + 2 + 1, by omega⟩ : Fin n)]
      · right
        refine ⟨by omega, ?_⟩
        rw [himg, funnelAut_core0A_false ha1 hd2 hk2, hs_a1]
        have hsj : M.step ⟨a + 2 + j, by omega⟩ false = ⟨n - 1, by omega⟩ := by
          apply Fin.ext; rw [funnelAut_step_false_val]; dsimp; split_ifs <;> omega
        rw [hsj]
        unfold fSet3Top
        change insert (⟨0, by omega⟩ : Fin n)
            (insert (⟨n - 1, by omega⟩ : Fin n) (insert (⟨a + 3, by omega⟩ : Fin n) A)) =
          insert (⟨a + 3, by omega⟩ : Fin n)
            (insert (⟨n - 1, by omega⟩ : Fin n) (insert (⟨0, by omega⟩ : Fin n) A))
        rw [finset_insert_insert_comm (⟨0, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n),
          finset_insert_insert_comm (⟨0, by omega⟩ : Fin n) (⟨a + 3, by omega⟩ : Fin n),
          finset_insert_insert_comm (⟨n - 1, by omega⟩ : Fin n) (⟨a + 3, by omega⟩ : Fin n)]
    · have ht_a1 : M.step ⟨a + 1, by omega⟩ true = ⟨a + 1, by omega⟩ := by
        apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
      left
      by_cases hj0 : j = 0
      · refine ⟨0, by omega, by omega, ?_⟩
        rw [himg, funnelAut_core0A_true ha1 hd2 hk2, ht_a1]
        have htj : M.step ⟨a + 2 + j, by omega⟩ true = ⟨a + 2 + 0, by omega⟩ := by
          apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
        rw [htj]; rfl
      · by_cases hjk : j < k
        · refine ⟨j + 1, by omega, by omega, ?_⟩
          rw [himg, funnelAut_core0A_true ha1 hd2 hk2, ht_a1]
          have htj : M.step ⟨a + 2 + j, by omega⟩ true = ⟨a + 2 + (j + 1), by omega⟩ := by
            apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
          rw [htj]; rfl
        · refine ⟨0, by omega, by omega, ?_⟩
          rw [himg, funnelAut_core0A_true ha1 hd2 hk2, ht_a1]
          have htj : M.step ⟨a + 2 + j, by omega⟩ true = ⟨a + 2 + 0, by omega⟩ := by
            apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
          rw [htj]; rfl
  have hstep_top : ∀ b : Bool,
      M.evalSet (fSet3Top n a hn) [b] = fSet3U1 n a hn ∨
      M.evalSet (fSet3Top n a hn) [b] = fSet3U2 n a hn := by
    intro b
    unfold fSet3Top
    rw [heval_ins2]
    cases b
    · left
      rw [funnelAut_core0A_false ha1 hd2 hk2]
      have hs1 : M.step ⟨a + 3, by omega⟩ false = ⟨a + 1, by omega⟩ := by
        apply Fin.ext; rw [funnelAut_step_false_val]; dsimp [s]; split_ifs <;> omega
      have hs2 : M.step ⟨n - 1, by omega⟩ false = ⟨n - 1, by omega⟩ := by
        apply Fin.ext; rw [funnelAut_step_false_val]; dsimp; split_ifs <;> omega
      rw [hs1, hs2]; rfl
    · right
      rw [funnelAut_core0A_true ha1 hd2 hk2]
      have ht1 : M.step ⟨a + 3, by omega⟩ true = ⟨a + 4, by omega⟩ := by
        apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
      have ht2 : M.step ⟨n - 1, by omega⟩ true = ⟨a + 2, by omega⟩ := by
        apply Fin.ext; rw [funnelAut_step_true_val]; dsimp [s]; split_ifs <;> omega
      rw [ht1, ht2]; rfl
  have hreach_k : ∀ w : List Bool, w.length ≤ k →
      ∃ (j : ℕ) (_ : j ≤ k), j ≤ w.length ∧
        M.evalSet S w = fSet3Chain n a j (by omega) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        intro _; exact ⟨0, by omega, le_refl 0, by simp [S]⟩
    | append_singleton u b ih =>
        intro hlen
        simp only [List.length_append, List.length_singleton] at hlen
        rcases ih (by omega) with ⟨j, hj, hj_le, hEq⟩
        rw [Semiautomaton.evalSet_append, hEq]
        rcases hstep_chain j hj b with ⟨j', hj', hj'_le, hEq'⟩ | ⟨hjk_eq, _⟩
        · exact ⟨j', hj', by simp; omega, hEq'⟩
        · omega
  have hreach_k1 : ∀ w : List Bool, w.length ≤ k + 1 →
      (∃ (j : ℕ) (_ : j ≤ k), M.evalSet S w = fSet3Chain n a j (by omega)) ∨
      M.evalSet S w = fSet3Top n a hn := by
    intro w hw
    by_cases hwk : w.length ≤ k
    · rcases hreach_k w hwk with ⟨j, hj, _, hEq⟩
      exact Or.inl ⟨j, hj, hEq⟩
    · have hw_eq : w.length = k + 1 := by omega
      have hne : w ≠ [] := by intro h; simp [h] at hw_eq
      rcases List.exists_cons_of_ne_nil (l := w.reverse) (by simpa using hne) with ⟨b, ur, hrev⟩
      have hw_split : w = ur.reverse ++ [b] := by
        have h1 := congr_arg List.reverse hrev; simpa using h1
      rw [hw_split] at hw_eq ⊢
      simp only [List.length_append, List.length_singleton] at hw_eq
      rcases hreach_k ur.reverse (by omega) with ⟨j, hj, _, hEq⟩
      rw [Semiautomaton.evalSet_append, hEq]
      rcases hstep_chain j hj b with ⟨j', hj', _, hEq'⟩ | ⟨_, hEqTop⟩
      · exact Or.inl ⟨j', hj', hEq'⟩
      · exact Or.inr hEqTop
  refine ⟨M, S, A, funnelAut_stronglyConnected ha1 hd2 hk2,
    funnelAut_synchronizing ha1 hd2 hk2, hScard, hAcard,
    nonempty_finIco (by omega) (by omega), hAS, ?_⟩
  intro w hw hav
  unfold Semiautomaton.AvoidsOrCompresses at hav
  have hnot_bad : ∀ T : Finset (Fin n),
      ((∃ (j : ℕ) (_ : j ≤ k), T = fSet3Chain n a j (by omega)) ∨
        T = fSet3Top n a hn ∨ T = fSet3U1 n a hn ∨ T = fSet3U2 n a hn) →
      ¬ (¬(A ⊆ T) ∨ T.card < S.card) := by
    intro T hT hbad
    rcases hT with ⟨j, _, rfl⟩ | rfl | rfl | rfl
    · rcases hbad with h1 | h2
      · exact h1 (hsub3 _ _ _)
      · rw [hchain_card j (by omega), hScard] at h2; omega
    · rcases hbad with h1 | h2
      · exact h1 (hsub3 _ _ _)
      · rw [htop_card, hScard] at h2; omega
    · rcases hbad with h1 | h2
      · exact h1 (hsub3 _ _ _)
      · rw [hU1_card, hScard] at h2; omega
    · rcases hbad with h1 | h2
      · exact h1 (hsub3 _ _ _)
      · rw [hU2_card, hScard] at h2; omega
  by_cases hwk1 : w.length ≤ k + 1
  · rcases hreach_k1 w hwk1 with hch | htp
    · exact hnot_bad _ (Or.inl hch) hav
    · exact hnot_bad _ (Or.inr (Or.inl htp)) hav
  · have hw_eq : w.length = k + 2 := by omega
    have hne : w ≠ [] := by intro h; simp [h] at hw_eq
    rcases List.exists_cons_of_ne_nil (l := w.reverse) (by simpa using hne) with ⟨b, ur, hrev⟩
    have hw_split : w = ur.reverse ++ [b] := by
      have h1 := congr_arg List.reverse hrev; simpa using h1
    rw [hw_split] at hw_eq hav
    simp only [List.length_append, List.length_singleton] at hw_eq
    rw [Semiautomaton.evalSet_append] at hav
    rcases hreach_k1 ur.reverse (by omega) with ⟨j, hj, hEq⟩ | hEqTop
    · rw [hEq] at hav
      rcases hstep_chain j hj b with ⟨j', hj', _, hEq'⟩ | ⟨_, hEqTop'⟩
      · exact hnot_bad _ (Or.inl ⟨j', hj', hEq'⟩) hav
      · exact hnot_bad _ (Or.inr (Or.inl hEqTop')) hav
    · rw [hEqTop] at hav
      rcases hstep_top b with h1 | h2
      · exact hnot_bad _ (Or.inr (Or.inr (Or.inl h1))) hav
      · exact hnot_bad _ (Or.inr (Or.inr (Or.inr h2))) hav

end AvoidCompress

end
