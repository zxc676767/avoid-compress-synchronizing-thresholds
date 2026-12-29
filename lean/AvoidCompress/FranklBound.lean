module

public import AvoidCompress.SubspaceBound

@[expose] public section

/-!
# Frankl's Skew Set-Pair Theorem and the Pin–Frankl Compression & Reset Bounds

Elementary linear-algebraic formalization over `ℚ` of:
1. **Frankl's Skew Set-Pair Theorem (1982)**: `m ≤ Nat.choose (k + 2) 2`.
2. **Subset Compression Bound (Theorem 1(ii))**: `≤ Nat.choose (n - |S| + 2) 2`.
3. **Combined Synchronizing Avoid-or-Compress Bound (Theorem 1(iii))**:
   `≤ min (n - |A|) (Nat.choose (n - |S| + 2) 2)`.
4. **Pin–Frankl Cubic Reset Threshold Corollary**: `≤ Nat.choose (n + 1) 3`.
-/

namespace AvoidCompress

open scoped BigOperators

section FranklSetPairs

/-- Exponent pairs `(a, b) ∈ ℕ × ℕ` of total degree `a + b ≤ k`. -/
def bivarExps (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1)).biUnion (fun a => (Finset.range (k + 1 - a)).image (fun b => (a, b)))

theorem mem_bivarExps {k : ℕ} {p : ℕ × ℕ} :
    p ∈ bivarExps k ↔ p.1 + p.2 ≤ k := by
  rcases p with ⟨a, b⟩
  simp only [bivarExps, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a', _, b', hb', rfl, rfl⟩
    omega
  · intro hab
    exact ⟨a, by omega, b, by omega, rfl, rfl⟩

theorem card_bivarExps : ∀ k : ℕ, (bivarExps k).card = Nat.choose (k + 2) 2
  | 0 => by decide
  | k + 1 => by
      have hsplit : bivarExps (k + 1) =
          bivarExps k ∪ (Finset.range (k + 2)).image (fun a => (a, k + 1 - a)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, mem_bivarExps, Finset.mem_image, Finset.mem_range,
          Prod.mk.injEq]
        constructor
        · intro h
          by_cases hle : a + b ≤ k
          · exact Or.inl hle
          · right
            exact ⟨a, by omega, rfl, by omega⟩
        · rintro (hle | ⟨a', ha', rfl, rfl⟩)
          · omega
          · omega
      have hdisj : Disjoint (bivarExps k)
          ((Finset.range (k + 2)).image (fun a => (a, k + 1 - a))) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        rw [mem_bivarExps] at h1
        simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
        rcases h2 with ⟨a', ha', rfl, rfl⟩
        omega
      have hinj : Function.Injective (fun a : ℕ => (a, k + 1 - a)) := by
        intro a₁ a₂ h
        exact (Prod.mk.inj h).1
      rw [hsplit, Finset.card_union_of_disjoint hdisj, card_bivarExps k,
        Finset.card_image_of_injective _ hinj, Finset.card_range]
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ (k + 2) 1]
      simp [Nat.choose_one_right]
      omega

/-- Monomial evaluation `(s₁, s₂) ↦ s₁^a * s₂^b`. -/
def evalMonom (p : ℕ × ℕ) (pt : ℚ × ℚ) : ℚ :=
  pt.1 ^ p.1 * pt.2 ^ p.2

/-- Bivariate evaluation map from degree-`≤ k` coefficients to values at `m` sample points. -/
def bivarEvalMap {m : ℕ} (k : ℕ) (pt : Fin m → ℚ × ℚ) :
    ({e // e ∈ bivarExps k} → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun c j := ∑ e : {e // e ∈ bivarExps k}, c e * evalMonom e.1 (pt j)
  map_add' c₁ c₂ := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

theorem evalMonom_mem_range_bivarEvalMap {m k : ℕ} (pt : Fin m → ℚ × ℚ)
    {p : ℕ × ℕ} (hp : p ∈ bivarExps k) :
    (fun j => evalMonom p (pt j)) ∈ LinearMap.range (bivarEvalMap k pt) := by
  classical
  let e₀ : {e // e ∈ bivarExps k} := ⟨p, hp⟩
  refine ⟨fun e => if e = e₀ then 1 else 0, ?_⟩
  ext j
  simp [bivarEvalMap, e₀]

/-- Symmetric quadratic root-annihilating polynomial `∏_{q ∈ X} (q^2 - q s₁ + s₂)`. -/
def skewPoly {Q : Type*} (emb : Q → ℚ) (X : Finset Q) (pt : ℚ × ℚ) : ℚ :=
  ∏ q ∈ X, (emb q ^ 2 - emb q * pt.1 + pt.2)

theorem skewPoly_mem_range_bivarEvalMap {Q : Type*} [DecidableEq Q] (emb : Q → ℚ)
    {m : ℕ} (pt : Fin m → ℚ × ℚ) :
    ∀ {k : ℕ} (X : Finset Q), X.card ≤ k →
      (fun j => skewPoly emb X (pt j)) ∈ LinearMap.range (bivarEvalMap k pt) := by
  intro k X
  induction X using Finset.induction_on generalizing k with
  | empty =>
      intro _
      have h00 : (0, 0) ∈ bivarExps k := by rw [mem_bivarExps]; simp
      have hmem := evalMonom_mem_range_bivarEvalMap pt h00
      convert hmem using 1
      ext j
      simp [skewPoly, evalMonom]
  | @insert q₀ X hnot ih =>
      intro hcard
      rw [Finset.card_insert_of_notMem hnot] at hcard
      cases k with
      | zero => omega
      | succ k =>
          have hX : X.card ≤ k := by omega
          rcases ih hX with ⟨c, hc⟩
          have hlin : ∀ e : {e // e ∈ bivarExps k},
              (fun j => (emb q₀ ^ 2 - emb q₀ * (pt j).1 + (pt j).2) * evalMonom e.1 (pt j)) ∈
                LinearMap.range (bivarEvalMap (k + 1) pt) := by
            rintro ⟨⟨a, b⟩, hab⟩
            rw [mem_bivarExps] at hab
            have h1 : (a, b) ∈ bivarExps (k + 1) := by rw [mem_bivarExps]; omega
            have h2 : (a + 1, b) ∈ bivarExps (k + 1) := by rw [mem_bivarExps]; omega
            have h3 : (a, b + 1) ∈ bivarExps (k + 1) := by rw [mem_bivarExps]; omega
            have hm1 := evalMonom_mem_range_bivarEvalMap pt h1
            have hm2 := evalMonom_mem_range_bivarEvalMap pt h2
            have hm3 := evalMonom_mem_range_bivarEvalMap pt h3
            have hcomb := Submodule.add_mem _
              (Submodule.sub_mem _
                (Submodule.smul_mem _ (emb q₀ ^ 2) hm1)
                (Submodule.smul_mem _ (emb q₀) hm2))
              hm3
            convert hcomb using 1
            ext j
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, evalMonom, pow_succ]
            ring
          have hsum_mem :
              (∑ e : {e // e ∈ bivarExps k},
                c e • (fun j => (emb q₀ ^ 2 - emb q₀ * (pt j).1 + (pt j).2) *
                  evalMonom e.1 (pt j))) ∈
                LinearMap.range (bivarEvalMap (k + 1) pt) :=
            Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ (c e) (hlin e))
          convert hsum_mem using 1
          ext j
          have hcj : (∑ e : {e // e ∈ bivarExps k}, c e * evalMonom e.1 (pt j)) =
              skewPoly emb X (pt j) := congr_fun hc j
          rw [skewPoly, Finset.prod_insert hnot]
          change (emb q₀ ^ 2 - emb q₀ * (pt j).1 + (pt j).2) * skewPoly emb X (pt j) = _
          rw [← hcj, Finset.mul_sum]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro e _
          ring

/-- Upper-triangular spanning lemma in `Fin m → ℚ`. -/
private theorem submodule_eq_top_of_upper_triangular {m : ℕ}
    (W : Submodule ℚ (Fin m → ℚ))
    (v : Fin m → (Fin m → ℚ))
    (hv_mem : ∀ i : Fin m, v i ∈ W)
    (hv_zero : ∀ i j : Fin m, i.1 < j.1 → v i j = 0)
    (hv_diag : ∀ j : Fin m, v j j ≠ 0) :
    W = ⊤ := by
  have haux : ∀ r : ℕ, r ≤ m →
      ∀ y : Fin m → ℚ, (∀ j : Fin m, r ≤ j.1 → y j = 0) → y ∈ W := by
    intro r
    induction r with
    | zero =>
        intro _ y hy
        have hy0 : y = 0 := by
          ext j
          exact hy j (Nat.zero_le _)
        rw [hy0]
        exact W.zero_mem
    | succ r ih =>
        intro hrm y hy
        let jr : Fin m := ⟨r, hrm⟩
        let coeff : ℚ := y jr / v jr jr
        let y' : Fin m → ℚ := y - coeff • v jr
        have hy'_vanish : ∀ j : Fin m, r ≤ j.1 → y' j = 0 := by
          intro j hj
          dsimp [y', coeff]
          by_cases heq : j.1 = r
          · have hjr : j = jr := Fin.ext heq
            subst hjr
            rw [div_mul_cancel₀ _ (hv_diag jr), sub_self]
          · have hgt : r < j.1 := lt_of_le_of_ne hj (Ne.symm heq)
            rw [hy j (by omega), hv_zero jr j hgt, mul_zero, sub_zero]
        have hy'_mem : y' ∈ W := ih (Nat.le_of_lt hrm) y' hy'_vanish
        have hy_eq : y = y' + coeff • v jr := by
          ext j
          simp [y']
        rw [hy_eq]
        exact W.add_mem hy'_mem (W.smul_mem coeff (hv_mem jr))
  rw [eq_top_iff]
  intro y _
  refine haux m (le_refl m) y ?_
  intro j hj
  omega

/-- **Frankl's Skew Set-Pair Theorem (1982)**:
If `X_0, ..., X_{m-1}` are subsets of `Q` of size at most `k` and `(u_j, v_j)` satisfy
`u_j ∉ X_j`, `v_j ∉ X_j`, and `∀ i < j, u_j ∈ X_i ∨ v_j ∈ X_i`, then `m ≤ Nat.choose (k + 2) 2`. -/
theorem frankl_skew_set_pairs {Q : Type*} [Fintype Q] [DecidableEq Q]
    {m k : ℕ} (X : Fin m → Finset Q)
    (u v : Fin m → Q)
    (hcard : ∀ i : Fin m, (X i).card ≤ k)
    (hdiag : ∀ j : Fin m, u j ∉ X j ∧ v j ∉ X j)
    (hskew : ∀ i j : Fin m, i.1 < j.1 → u j ∈ X i ∨ v j ∈ X i) :
    m ≤ Nat.choose (k + 2) 2 := by
  classical
  let eqv := Fintype.equivFin Q
  let emb : Q → ℚ := fun q => ((eqv q).1 : ℚ)
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ h
    have hnat : (eqv q₁).1 = (eqv q₂).1 := Nat.cast_injective h
    exact eqv.injective (Fin.ext hnat)
  let pt : Fin m → ℚ × ℚ := fun j => (emb (u j) + emb (v j), emb (u j) * emb (v j))
  have hfactor : ∀ (q : Q) (j : Fin m),
      emb q ^ 2 - emb q * (pt j).1 + (pt j).2 =
        (emb q - emb (u j)) * (emb q - emb (v j)) := by
    intro q j
    dsimp [pt]
    ring
  let vec : Fin m → (Fin m → ℚ) := fun i j => skewPoly emb (X i) (pt j)
  have hvec_mem : ∀ i : Fin m, vec i ∈ LinearMap.range (bivarEvalMap k pt) :=
    fun i => skewPoly_mem_range_bivarEvalMap emb pt (X i) (hcard i)
  have hvec_zero : ∀ i j : Fin m, i.1 < j.1 → vec i j = 0 := by
    intro i j hij
    dsimp [vec, skewPoly]
    rcases hskew i j hij with huj | hvj
    · refine Finset.prod_eq_zero huj ?_
      rw [hfactor, sub_self, zero_mul]
    · refine Finset.prod_eq_zero hvj ?_
      rw [hfactor, sub_self, mul_zero]
  have hvec_diag : ∀ j : Fin m, vec j j ≠ 0 := by
    intro j
    change (∏ q ∈ X j, (emb q ^ 2 - emb q * (pt j).1 + (pt j).2)) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    rw [hfactor]
    rcases hdiag j with ⟨huj, hvj⟩
    have h1 : emb q - emb (u j) ≠ 0 := by
      intro h0
      exact huj (hemb_inj (sub_eq_zero.mp h0) ▸ hq)
    have h2 : emb q - emb (v j) ≠ 0 := by
      intro h0
      exact hvj (hemb_inj (sub_eq_zero.mp h0) ▸ hq)
    exact mul_ne_zero h1 h2
  have htop : LinearMap.range (bivarEvalMap k pt) = ⊤ :=
    submodule_eq_top_of_upper_triangular _ vec hvec_mem hvec_zero hvec_diag
  have hrn := LinearMap.finrank_range_add_finrank_ker (bivarEvalMap k pt)
  rw [htop, finrank_top] at hrn
  have hcod : Module.finrank ℚ (Fin m → ℚ) = m := by
    rw [Module.finrank_pi ℚ, Fintype.card_fin]
  have hdom : Module.finrank ℚ ({e // e ∈ bivarExps k} → ℚ) = Nat.choose (k + 2) 2 := by
    rw [Module.finrank_pi ℚ, Fintype.card_coe, card_bivarExps]
  omega

end FranklSetPairs

namespace Semiautomaton

section CompressionBounds

variable {Q Sigma : Type*} [Fintype Q] [DecidableEq Q]

/-- **Theorem 1(ii) (Frankl–Pin Subset Compression Bound)**:
If `S ⊆ Q` is compressible in an `n`-state semiautomaton `M`, then `S` admits a compressing word
of length at most `Nat.choose (n - |S| + 2) 2`. -/
theorem subset_compress_frankl_bound (M : Semiautomaton Q Sigma)
    {S : Finset Q} (hcomp : M.IsCompressible S) :
    ∃ w : List Sigma, w.length ≤ Nat.choose (Fintype.card Q - S.card + 2) 2 ∧
      (M.evalSet S w).card < S.card := by
  classical
  let P : ℕ → Prop := fun L => ∃ w : List Sigma, w.length = L ∧ (M.evalSet S w).card < S.card
  have hP : ∃ L, P L := by
    rcases hcomp with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, hw⟩
  let m := Nat.find hP
  rcases Nat.find_spec hP with ⟨w₀, hlen₀, hlt₀⟩
  refine ⟨w₀, ?_, hlt₀⟩
  rw [hlen₀]
  let S_step : Fin m → Finset Q := fun i => M.evalSet S (w₀.take i.1)
  have hS_card : ∀ i : Fin m, (S_step i).card = S.card := by
    intro i
    have hle : (S_step i).card ≤ S.card := M.card_evalSet_le S (w₀.take i.1)
    by_contra hne
    have hlt : (S_step i).card < S.card := lt_of_le_of_ne hle hne
    have hi_le : i.1 ≤ w₀.length := by omega
    have htake_len : (w₀.take i.1).length = i.1 := by
      rw [List.length_take, min_eq_left hi_le]
    exact Nat.find_min hP i.2 ⟨w₀.take i.1, htake_len, hlt⟩
  let X : Fin m → Finset Q := fun i => Finset.univ \ S_step i
  have hX_card : ∀ i : Fin m, (X i).card ≤ Fintype.card Q - S.card := by
    intro i
    dsimp [X]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS_card i]
  have hpair : ∀ j : Fin m, ∃ p : Q × Q,
      p.1 ∈ S_step j ∧ p.2 ∈ S_step j ∧ p.1 ≠ p.2 ∧
      M.eval p.1 (w₀.drop j.1) = M.eval p.2 (w₀.drop j.1) := by
    intro j
    have hnot_inj : ¬ Set.InjOn (fun q => M.eval q (w₀.drop j.1)) (S_step j : Set Q) := by
      intro hinj
      have hcard_eq : (M.evalSet (S_step j) (w₀.drop j.1)).card = (S_step j).card :=
        Finset.card_image_of_injOn hinj
      rw [← evalSet_append, List.take_append_drop, hS_card j] at hcard_eq
      omega
    rw [Set.InjOn] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨u, hu, v, hv, heq, hne⟩
    exact ⟨(u, v), hu, hv, hne, heq⟩
  let uv : Fin m → Q × Q := fun j => Classical.choose (hpair j)
  have huv_spec : ∀ j : Fin m,
      (uv j).1 ∈ S_step j ∧ (uv j).2 ∈ S_step j ∧ (uv j).1 ≠ (uv j).2 ∧
      M.eval (uv j).1 (w₀.drop j.1) = M.eval (uv j).2 (w₀.drop j.1) :=
    fun j => Classical.choose_spec (hpair j)
  refine frankl_skew_set_pairs X (fun j => (uv j).1) (fun j => (uv j).2) hX_card ?_ ?_
  · intro j
    rcases huv_spec j with ⟨hu, hv, _, _⟩
    dsimp [X]
    simp [hu, hv]
  · intro i j hij
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hnu, hnv⟩
    dsimp [X] at hnu hnv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not] at hnu hnv
    rcases huv_spec j with ⟨_, _, hne, hmerge⟩
    let w' := w₀.take i.1 ++ w₀.drop j.1
    have hcomp' : (M.evalSet S w').card < S.card := by
      rw [evalSet_append, ← hS_card i]
      exact M.card_evalSet_lt_of_merge hnu hnv hne hmerge
    have hi_le : i.1 ≤ w₀.length := by omega
    have hlen' : w'.length < m := by
      simp only [w', List.length_append, List.length_take, List.length_drop, min_eq_left hi_le]
      omega
    exact Nat.find_min hP hlen' ⟨w', rfl, hcomp'⟩

/-- **Theorem 1(iii) (Combined Synchronizing Avoid-or-Compress Upper Bound)**:
In any synchronizing `n`-state semiautomaton `M`, for any nonempty `A ⊂ S ⊆ Q`, there exists
an avoid-or-compress word `w` of length at most `min (n - |A|) (Nat.choose (n - |S| + 2) 2)`. -/
theorem sync_avoid_or_compress_combined_bound (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) {S A : Finset Q} (hAne : A.Nonempty) (hAS : A ⊂ S) :
    ∃ w : List Sigma,
      w.length ≤ min (Fintype.card Q - A.card) (Nat.choose (Fintype.card Q - S.card + 2) 2) ∧
      M.AvoidsOrCompresses S A w := by
  by_cases hle : Fintype.card Q - A.card ≤ Nat.choose (Fintype.card Q - S.card + 2) 2
  · rw [min_eq_left hle]
    exact M.sync_avoid_or_compress_subspace_bound hsync hAne hAS
  · rw [min_eq_right (le_of_not_ge hle)]
    have hS2 : 2 ≤ S.card := by
      rcases hAne with ⟨a, ha⟩
      rcases Finset.exists_of_ssubset hAS with ⟨b, hbS, hbA⟩
      have hab : a ≠ b := by intro h; exact hbA (h ▸ ha)
      have hsub : ({a, b} : Finset Q) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hAS.1 ha
        · exact hbS
      calc
        2 = ({a, b} : Finset Q).card := by rw [Finset.card_pair hab]
        _ ≤ S.card := Finset.card_le_card hsub
    rcases M.subset_compress_frankl_bound (hsync.isCompressible hS2) with ⟨w, hlen, hcomp⟩
    exact ⟨w, hlen, Or.inr hcomp⟩

/-- Binomial identity `∑_{j=0}^{r-1} C(j + 2, 2) = C(r + 2, 3)`. -/
private theorem sum_choose_two :
    ∀ r : ℕ, (∑ j ∈ Finset.range r, Nat.choose (j + 2) 2) = Nat.choose (r + 2) 3
  | 0 => by decide
  | r + 1 => by
      rw [Finset.sum_range_succ, sum_choose_two r]
      have hch : Nat.choose ((r + 2) + 1) 3 = Nat.choose (r + 2) 2 + Nat.choose (r + 2) 3 :=
        Nat.choose_succ_succ (r + 2) 2
      rw [show r + 1 + 2 = (r + 2) + 1 by omega]
      omega

/-- Stepwise reset accumulator using `subset_compress_frankl_bound`. -/
private theorem shrink_to_singleton_frankl (M : Semiautomaton Q Sigma)
    (hsync : M.IsSynchronizing) :
    ∀ (rem : ℕ) (T : Finset Q),
      T.card ≤ rem + 1 →
      ∃ w : List Sigma,
        w.length ≤ (∑ j ∈ Finset.range (Fintype.card Q - 1), Nat.choose (j + 2) 2) -
          (∑ j ∈ Finset.range (Fintype.card Q - (rem + 1)), Nat.choose (j + 2) 2) ∧
        (M.evalSet T w).card ≤ 1
  | 0, T, hT => ⟨[], by simp, by simpa using hT⟩
  | rem + 1, T, hT => by
      change ∃ w : List Sigma,
        w.length ≤ (∑ j ∈ Finset.range (Fintype.card Q - 1), Nat.choose (j + 2) 2) -
          (∑ j ∈ Finset.range (Fintype.card Q - (rem + 2)), Nat.choose (j + 2) 2) ∧
        (M.evalSet T w).card ≤ 1
      by_cases hle : T.card ≤ rem + 1
      · rcases shrink_to_singleton_frankl M hsync rem T hle with ⟨w, hlen, hcard⟩
        refine ⟨w, hlen.trans ?_, hcard⟩
        have hsub : Fintype.card Q - (rem + 2) ≤ Fintype.card Q - (rem + 1) := by omega
        have hsum_le :
            (∑ j ∈ Finset.range (Fintype.card Q - (rem + 2)), Nat.choose (j + 2) 2) ≤
            (∑ j ∈ Finset.range (Fintype.card Q - (rem + 1)), Nat.choose (j + 2) 2) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hsub)
        omega
      · have hT_eq : T.card = rem + 2 := by omega
        have hT_le_n : T.card ≤ Fintype.card Q := Finset.card_le_univ T
        have hT2 : 2 ≤ T.card := by omega
        rcases M.subset_compress_frankl_bound (hsync.isCompressible hT2) with ⟨w₁, hlen₁, hlt₁⟩
        have hrem' : (M.evalSet T w₁).card ≤ rem + 1 := by omega
        rcases shrink_to_singleton_frankl M hsync rem (M.evalSet T w₁) hrem' with ⟨w₂, hlen₂, hcard₂⟩
        refine ⟨w₁ ++ w₂, ?_, by rw [evalSet_append]; exact hcard₂⟩
        rw [List.length_append]
        have hk_eq : Fintype.card Q - (rem + 1) = (Fintype.card Q - (rem + 2)) + 1 := by omega
        have hsplit_sum :
            (∑ j ∈ Finset.range (Fintype.card Q - (rem + 1)), Nat.choose (j + 2) 2) =
            (∑ j ∈ Finset.range (Fintype.card Q - (rem + 2)), Nat.choose (j + 2) 2) +
              Nat.choose (Fintype.card Q - (rem + 2) + 2) 2 := by
          rw [hk_eq, Finset.sum_range_succ]
        have htop_ge :
            (∑ j ∈ Finset.range (Fintype.card Q - (rem + 1)), Nat.choose (j + 2) 2) ≤
            (∑ j ∈ Finset.range (Fintype.card Q - 1), Nat.choose (j + 2) 2) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [hT_eq] at hlen₁
        omega

/-- **Corollary (Pin–Frankl Reset Threshold Bound, 1982)**:
Every synchronizing `n`-state semiautomaton (`n ≥ 1`) admits a reset word of length at most
`Nat.choose (n + 1) 3` (`= (n^3 - n) / 6`). -/
theorem pin_frankl_reset_bound (M : Semiautomaton Q Sigma) [Nonempty Q]
    (hsync : M.IsSynchronizing) :
    ∃ w : List Sigma,
      w.length ≤ Nat.choose (Fintype.card Q + 1) 3 ∧
      (M.evalSet Finset.univ w).card ≤ 1 := by
  have hn : 1 ≤ Fintype.card Q := Fintype.card_pos
  have huniv : (Finset.univ : Finset Q).card ≤ (Fintype.card Q - 1) + 1 := by
    rw [Finset.card_univ]
    omega
  rcases shrink_to_singleton_frankl M hsync (Fintype.card Q - 1) Finset.univ huniv
    with ⟨w, hlen, hcard⟩
  refine ⟨w, ?_, hcard⟩
  have hzero : Fintype.card Q - ((Fintype.card Q - 1) + 1) = 0 := by omega
  rw [hzero, Finset.range_zero, Finset.sum_empty, Nat.sub_zero,
    sum_choose_two (Fintype.card Q - 1)] at hlen
  rw [show Fintype.card Q - 1 + 2 = Fintype.card Q + 1 by omega] at hlen
  exact hlen

end CompressionBounds

end Semiautomaton

end AvoidCompress

end
