import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
open Finset
open scoped BigOperators
noncomputable section
namespace RoundSix
open Classical

/- The good-prefix implication holds for every candidate vertex cut,
   so the current known set can include arbitrary additional prefixes.
   cutTargets are the target-to-sink arcs crossing the cut. -/
theorem cutBound {V : Type} (early known T X lost cutTargets : Finset V) (Q : ℕ)
    (inc : early ⊆ known) (alive : Disjoint known lost)
    (event : Disjoint early lost → (T ∩ lost).card ≤ Q * X.card)
    (mustCut : T \ lost ⊆ cutTargets) :
    T.card ≤ Q * X.card + cutTargets.card := by
  have e := event (Disjoint.mono_left inc alive)
  have t := card_le_card mustCut
  have h := card_inter_add_card_sdiff T lost
  omega

/- Simultaneous optimality holds for every target path, including when
   the returned matching also contains isolated zero-cost circuits. -/
theorem allPaths {V : Type} (T : Finset V) (length dist : V → ℝ) (cycles : ℝ)
    (lower : ∀ v ∈ T, dist v ≤ length v) (nonneg : 0 ≤ cycles)
    (optimal : (∑ v ∈ T, length v) + cycles ≤ ∑ v ∈ T, dist v) :
    cycles = 0 ∧ ∀ v ∈ T, length v = dist v := by
  have a := sum_le_sum lower
  constructor
  · linarith
  · intro v hv
    by_contra hn
    have b := sum_lt_sum lower ⟨v,hv,lt_of_le_of_ne (lower v hv) (Ne.symm hn)⟩
    linarith

/- If the candidate shortest-path labels are feasible, each represented
   walk from its root has nonnegative slack. A tight walk is a certificate. -/
inductive Walk {V : Type} (arc : V → V → ℝ → Prop) (r : V) : V → ℝ → Prop
| start : Walk arc r r 0
| step {u v : V} {d c : ℝ} : Walk arc r u d → arc u v c → Walk arc r v (d+c)

theorem attained {V : Type} (arc : V → V → ℝ → Prop) (r : V)
    (price : V → ℝ) (z : price r = 0)
    (feas : ∀ u v c, arc u v c → price v ≤ price u+c)
    (tight : ∀ v, ∃ d, Walk (fun u w c => arc u w c ∧ price w = price u+c) r v d) :
    (∀ v d, Walk arc r v d → price v ≤ d) ∧ ∀ v, Walk arc r v (price v) := by
  constructor
  · intro v d h
    induction h with
    | start => exact le_of_eq z
    | step h a ih => exact (feas _ _ _ a).trans (add_le_add_right ih _)
  · have aux : ∀ v d, Walk (fun u w c => arc u w c ∧ price w = price u+c) r v d →
        Walk arc r v d ∧ price v = d := by
      intro v d h
      induction h with
      | start => exact ⟨Walk.start,z⟩
      | step h a ih => exact ⟨Walk.step ih.1 a.1,a.2.trans (congrArg (fun t => t+_) ih.2)⟩
    intro v
    obtain ⟨d,h⟩ := tight v
    obtain ⟨w,e⟩ := aux v d h
    rw [e]
    exact w

/- For a fixed query, covered j says that the active minimum is at or below
   one roof of level j. The set low j consists of strictly better old records.
   If coverage failed below a covering level, its list would have been purged.
   No monotonicity of the roofs is assumed. -/
theorem bottom {V : Type} (top : ℕ) (low keep : ℕ → Finset V)
    (deleted : Finset V) (covered : ℕ → Prop) (scale : ℕ → ℕ)
    (last : covered top)
    (enough : ∀ j, j < top → ¬ covered j → scale j ≤ (low j).card)
    (dead : ∀ j, j < top → low j ⊆ deleted)
    (nested : ∀ j, j < top → covered (j+1) → low j ⊆ keep (j+1))
    (active : ∀ j, j < top → covered (j+1) →
        (keep (j+1) ∩ deleted).card < scale j) : covered 0 := by
  by_contra miss
  have h : ∀ j, j ≤ top → ¬covered j := by
    intro j
    induction j with
    | zero => intro; exact miss
    | succ j ih =>
      intro hj hit
      have jt : j < top := hj
      have sub : low j ⊆ keep (j+1) ∩ deleted := subset_inter (nested j jt hit) (dead j jt)
      exact Nat.not_lt_of_le ((enough j jt (ih jt.le)).trans (card_le_card sub)) (active j jt hit)
  exact h top le_rfl last

/- A matching accepted by the final independent certificate is optimal
   no matter how the internal geometric structure selected its candidates. -/
theorem finalCheck {V : Type} [Fintype V] (c : V → V → ℝ) (x y : V → ℝ)
    (M : Equiv.Perm V)
    (feas : ∀ i j, x i - y j ≤ c i j)
    (tight : ∀ i, x i - y (M i) = c i (M i)) (N : Equiv.Perm V) :
    ∑ i, c i (M i) ≤ ∑ i, c i (N i) := by
  calc
    ∑ i, c i (M i) = ∑ i, (x i - y (M i)) := sum_congr rfl (fun i _ => (tight i).symm)
    _ = ∑ i, (x i - y (N i)) := by
      rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp M y, Equiv.sum_comp N y]
    _ ≤ ∑ i, c i (N i) := sum_le_sum (fun i _ => feas i _)

#print axioms cutBound
#print axioms allPaths
#print axioms attained
#print axioms bottom
#print axioms finalCheck
end RoundSix

