module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Deterministic Finite Semiautomata and Avoid-or-Compress Thresholds

Foundational definitions and structural lemmas for deterministic finite complete
semiautomata `M = (Q, Sigma, step)`, word action on states and state subsets,
avoidability, subset compressibility, synchronizability, strong connectivity,
Černý's pair synchronization criterion, and the avoid-or-compress predicate of
Szykuła (Lemma 3 and Open Problem 4, *EPTCS* 451, 2026).
-/

namespace AvoidCompress

/-- A deterministic complete semiautomaton over state type `Q` and alphabet `Sigma`. -/
structure Semiautomaton (Q : Type*) (Sigma : Type*) where
  step : Q → Sigma → Q

namespace Semiautomaton

variable {Q Sigma : Type*}

/-- Action of a word `w : List Sigma` on a state `q : Q`. -/
def eval (M : Semiautomaton Q Sigma) (q : Q) (w : List Sigma) : Q :=
  w.foldl M.step q

@[simp]
theorem eval_nil (M : Semiautomaton Q Sigma) (q : Q) : M.eval q [] = q := rfl

@[simp]
theorem eval_cons (M : Semiautomaton Q Sigma) (q : Q) (c : Sigma) (w : List Sigma) :
    M.eval q (c :: w) = M.eval (M.step q c) w := rfl

@[simp]
theorem eval_singleton (M : Semiautomaton Q Sigma) (q : Q) (c : Sigma) :
    M.eval q [c] = M.step q c := rfl

theorem eval_append (M : Semiautomaton Q Sigma) (q : Q) (u v : List Sigma) :
    M.eval q (u ++ v) = M.eval (M.eval q u) v := by
  simp [eval, List.foldl_append]

theorem eval_replicate_succ (M : Semiautomaton Q Sigma) (q : Q) (c : Sigma) (k : ℕ) :
    M.eval q (List.replicate (k + 1) c) = M.eval (M.step q c) (List.replicate k c) := rfl

theorem eval_replicate_succ' (M : Semiautomaton Q Sigma) (q : Q) (c : Sigma) (k : ℕ) :
    M.eval q (List.replicate (k + 1) c) = M.step (M.eval q (List.replicate k c)) c := by
  rw [List.replicate_succ', eval_append, eval_singleton]

/-- Action of a word `w : List Sigma` on a finite subset of states `S : Finset Q`. -/
def evalSet [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q) (w : List Sigma) :
    Finset Q :=
  S.image (fun q => M.eval q w)

@[simp]
theorem mem_evalSet [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q)
    (w : List Sigma) (x : Q) :
    x ∈ M.evalSet S w ↔ ∃ q ∈ S, M.eval q w = x :=
  Finset.mem_image

@[simp]
theorem evalSet_nil [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q) :
    M.evalSet S [] = S := by
  simp [evalSet]

theorem evalSet_cons [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q)
    (c : Sigma) (w : List Sigma) :
    M.evalSet S (c :: w) = M.evalSet (S.image (fun q => M.step q c)) w := by
  ext x
  simp only [mem_evalSet, Finset.mem_image, eval_cons]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨M.step q c, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, rfl⟩

theorem evalSet_singleton [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q)
    (c : Sigma) :
    M.evalSet S [c] = S.image (fun q => M.step q c) := by
  simp [evalSet]

theorem evalSet_append [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q)
    (u v : List Sigma) :
    M.evalSet S (u ++ v) = M.evalSet (M.evalSet S u) v := by
  ext x
  simp only [mem_evalSet, eval_append]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨M.eval q u, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, rfl⟩

theorem evalSet_mono [DecidableEq Q] (M : Semiautomaton Q Sigma) {S T : Finset Q}
    (h : S ⊆ T) (w : List Sigma) :
    M.evalSet S w ⊆ M.evalSet T w :=
  Finset.image_subset_image h

theorem evalSet_union [DecidableEq Q] (M : Semiautomaton Q Sigma) (S T : Finset Q)
    (w : List Sigma) :
    M.evalSet (S ∪ T) w = M.evalSet S w ∪ M.evalSet T w :=
  Finset.image_union _ _

theorem card_evalSet_le [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q)
    (w : List Sigma) :
    (M.evalSet S w).card ≤ S.card :=
  Finset.card_image_le

/-- A state `q` is avoidable from the full state set if some word excludes `q` from the image. -/
def IsAvoidable [Fintype Q] [DecidableEq Q] (M : Semiautomaton Q Sigma) (q : Q) : Prop :=
  ∃ w : List Sigma, q ∉ M.evalSet Finset.univ w

/-- At least one state in `A` is avoidable from the full state set `Q` (hypothesis of Lemma 3). -/
def HasAvoidableState [Fintype Q] [DecidableEq Q] (M : Semiautomaton Q Sigma)
    (A : Finset Q) : Prop :=
  ∃ q ∈ A, M.IsAvoidable q

/-- A subset `S` is compressible if some word strictly decreases its cardinality. -/
def IsCompressible [DecidableEq Q] (M : Semiautomaton Q Sigma) (S : Finset Q) : Prop :=
  ∃ w : List Sigma, (M.evalSet S w).card < S.card

/-- An automaton is synchronizing if some reset word maps the full state set to at most 1 state. -/
def IsSynchronizing [Fintype Q] [DecidableEq Q] (M : Semiautomaton Q Sigma) : Prop :=
  ∃ w : List Sigma, (M.evalSet Finset.univ w).card ≤ 1

/-- Every pair of states can be merged by some word. -/
def PairsSynchronizable (M : Semiautomaton Q Sigma) : Prop :=
  ∀ p q : Q, ∃ w : List Sigma, M.eval p w = M.eval q w

/-- Strong connectivity: every state is reachable from every state. -/
def IsStronglyConnected (M : Semiautomaton Q Sigma) : Prop :=
  ∀ p q : Q, ∃ w : List Sigma, M.eval p w = q

/-- A word `w` avoids `A` from `S` (`¬(A ⊆ δ(S, w))`) or compresses `S` (`|δ(S, w)| < |S|`). -/
def AvoidsOrCompresses [DecidableEq Q] (M : Semiautomaton Q Sigma) (S A : Finset Q)
    (w : List Sigma) : Prop :=
  ¬(A ⊆ M.evalSet S w) ∨ (M.evalSet S w).card < S.card

/-- If two distinct elements of `T` merge under `w`, `evalSet T w` has strictly smaller card. -/
theorem card_evalSet_lt_of_merge [DecidableEq Q] (M : Semiautomaton Q Sigma)
    {T : Finset Q} {u v : Q} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v)
    {w : List Sigma} (hm : M.eval u w = M.eval v w) :
    (M.evalSet T w).card < T.card := by
  have hsub : M.evalSet T w ⊆ (T.erase v).image (fun q => M.eval q w) := by
    intro x hx
    rcases mem_evalSet M T w x |>.mp hx with ⟨q, hq, rfl⟩
    rw [Finset.mem_image]
    by_cases hqv : q = v
    · subst hqv
      exact ⟨u, Finset.mem_erase.mpr ⟨hne, hu⟩, hm⟩
    · exact ⟨q, Finset.mem_erase.mpr ⟨hqv, hq⟩, rfl⟩
  calc
    (M.evalSet T w).card ≤ ((T.erase v).image (fun q => M.eval q w)).card :=
      Finset.card_le_card hsub
    _ ≤ (T.erase v).card := Finset.card_image_le
    _ < T.card := Finset.card_erase_lt_of_mem hv

/-- Auxiliary shrinking lemma for Černý's pair criterion. -/
private theorem shrink_subset_of_pairs [DecidableEq Q] (M : Semiautomaton Q Sigma)
    (hpairs : M.PairsSynchronizable) :
    ∀ k : ℕ, ∀ T : Finset Q, T.card ≤ k → ∃ w : List Sigma, (M.evalSet T w).card ≤ 1
  | 0, T, hT => ⟨[], by simp [Nat.le_zero.mp hT]⟩
  | 1, T, hT => ⟨[], by simpa using hT⟩
  | k + 2, T, hT => by
      by_cases hle : T.card ≤ k + 1
      · exact shrink_subset_of_pairs M hpairs (k + 1) T hle
      · have hgt : 1 < T.card := by omega
        rcases Finset.one_lt_card.mp hgt with ⟨u, hu, v, hv, hne⟩
        rcases hpairs u v with ⟨w₁, hw₁⟩
        have hlt : (M.evalSet T w₁).card < T.card :=
          M.card_evalSet_lt_of_merge hu hv hne hw₁
        have hle' : (M.evalSet T w₁).card ≤ k + 1 := by omega
        rcases shrink_subset_of_pairs M hpairs (k + 1) (M.evalSet T w₁) hle' with ⟨w₂, hw₂⟩
        refine ⟨w₁ ++ w₂, ?_⟩
        rw [evalSet_append]
        exact hw₂

/-- Černý's pair synchronization criterion: a finite nonempty semiautomaton is synchronizing
if and only if every pair of states can be merged. -/
theorem isSynchronizing_iff_pairsSynchronizable [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (M : Semiautomaton Q Sigma) :
    M.IsSynchronizing ↔ M.PairsSynchronizable := by
  constructor
  · rintro ⟨w, hw⟩ p q
    refine ⟨w, ?_⟩
    have hp : M.eval p w ∈ M.evalSet Finset.univ w :=
      Finset.mem_image_of_mem _ (Finset.mem_univ p)
    have hq : M.eval q w ∈ M.evalSet Finset.univ w :=
      Finset.mem_image_of_mem _ (Finset.mem_univ q)
    exact Finset.card_le_one.mp hw (M.eval p w) hp (M.eval q w) hq
  · intro hpairs
    exact shrink_subset_of_pairs M hpairs (Fintype.card Q) Finset.univ (le_refl _)

/-- Every subset of size at least 2 in a synchronizing automaton is compressible. -/
theorem IsSynchronizing.isCompressible [Fintype Q] [DecidableEq Q]
    {M : Semiautomaton Q Sigma} (hsync : M.IsSynchronizing)
    {S : Finset Q} (hS : 2 ≤ S.card) :
    M.IsCompressible S := by
  rcases hsync with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  have hsub : M.evalSet S w ⊆ M.evalSet Finset.univ w :=
    M.evalSet_mono (Finset.subset_univ S) w
  have hle : (M.evalSet S w).card ≤ 1 := (Finset.card_le_card hsub).trans hw
  omega

/-- In a strongly connected synchronizing automaton with at least 2 states, every state is
avoidable from `Q`. -/
theorem isAvoidable_of_sc_sync [Fintype Q] [DecidableEq Q]
    {M : Semiautomaton Q Sigma} (hsc : M.IsStronglyConnected) (hsync : M.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) (q : Q) :
    M.IsAvoidable q := by
  rcases hsync with ⟨w₀, hw₀⟩
  have hne : (Finset.univ : Finset Q).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  rcases hne with ⟨p₀, _⟩
  let z := M.eval p₀ w₀
  have hsub : M.evalSet Finset.univ w₀ ⊆ {z} := by
    intro x hx
    rcases mem_evalSet M Finset.univ w₀ x |>.mp hx with ⟨p, _, rfl⟩
    have h1 : M.eval p w₀ ∈ M.evalSet Finset.univ w₀ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ p)
    have h2 : z ∈ M.evalSet Finset.univ w₀ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ p₀)
    rw [Finset.mem_singleton]
    exact Finset.card_le_one.mp hw₀ _ h1 _ h2
  have hex : ∃ r : Q, r ≠ q := by
    have hgt : 1 < (Finset.univ : Finset Q).card := by
      rw [Finset.card_univ]
      omega
    rcases Finset.one_lt_card.mp hgt with ⟨a, _, b, _, hab⟩
    by_cases haq : a = q
    · exact ⟨b, by intro hbq; exact hab (haq.trans hbq.symm)⟩
    · exact ⟨a, haq⟩
  rcases hex with ⟨r, hrq⟩
  rcases hsc z r with ⟨w₁, hw₁⟩
  refine ⟨w₀ ++ w₁, ?_⟩
  rw [evalSet_append]
  intro hmem
  have hsub' : M.evalSet (M.evalSet Finset.univ w₀) w₁ ⊆ M.evalSet {z} w₁ :=
    M.evalSet_mono hsub w₁
  have hmem' := hsub' hmem
  simp only [evalSet, Finset.image_singleton, Finset.mem_singleton] at hmem'
  exact hrq (hw₁.symm.trans hmem'.symm)

theorem hasAvoidableState_of_sc_sync [Fintype Q] [DecidableEq Q]
    {M : Semiautomaton Q Sigma} (hsc : M.IsStronglyConnected) (hsync : M.IsSynchronizing)
    (hn : 2 ≤ Fintype.card Q) {A : Finset Q} (hA : A.Nonempty) :
    M.HasAvoidableState A := by
  rcases hA with ⟨q, hq⟩
  exact ⟨q, hq, isAvoidable_of_sc_sync hsc hsync hn q⟩

end Semiautomaton

end AvoidCompress

end
