import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
open Finset
open scoped BigOperators
noncomputable section
namespace RankFour
open Classical

variable {I J : Type} [Fintype I] [Fintype J]
def ind (P : Prop) : ℕ := if P then 1 else 0

def flag (x y : ℝ) (z : Prop) := ind (x > y ∨ (x = y ∧ z))

lemma monotoneFlag {a b x y : ℝ} {s t : Prop}
    (hyp : x - y ≤ a - b) (tie : x - y = a - b → t → s) :
    flag b y t ≤ flag a x s := by
  unfold flag ind
  split
  · rename_i hb
    have h : a > x ∨ a = x ∧ s := by
      rcases hb with h | ⟨h, ht⟩
      · exact Or.inl (by linarith)
      · rcases lt_or_eq_of_le (show x ≤ a by linarith) with H | H
        · exact Or.inl H
        · exact Or.inr ⟨H.symm,tie (by linarith) ht⟩
    simp only [if_pos h]
    exact le_rfl
  · exact Nat.zero_le _

theorem weakGap
    (c : I → I → ℝ) (p q : J → I → ℝ)
    (M : J → Equiv.Perm I) (w h : ℕ)
    (weak : ∀ t i, c i (M t i) ≤ p t i - q t (M t i))
    (budget : ∀ i j, ∑ t, ind (c i j < p t i - q t j) ≤ h)
    (x y : I → ℝ) (feas : ∀ i j, x i - y j ≤ c i j)
    (mate : Equiv.Perm I) (free : I → Prop) (u v : I → Prop)
    (mark : ∀ i j, x i - y j = c i j → v j → u i)
    (kept : ∀ i, ¬free i → x i - y (mate i) = c i (mate i) ∧ (u i ↔ v (mate i)))
    (exposed : ∀ i, free i → ¬u i ∧ v (mate i) ∧
       (w+1 ≤ ∑ t, ind (p t i ≤ x i)) ∧ (∀ t, y (mate i) ≤ q t (mate i))) :
    (∑ i, ind (free i)) * (w+1) ≤ (∑ i, ind (¬ free i)) * h := by
  let R := fun i => ∑ t, flag (p t i) (x i) (u i)
  let B := fun i => ∑ t, flag (q t i) (y i) (v i)
  have lower : ∑ i, B i ≤ ∑ i, R i := by
    unfold B R
    rw [sum_comm, sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
    apply sum_le_sum
    intro t _
    rw [← Equiv.sum_comp (M t) (fun i => flag (q t i) (y i) (v i))]
    apply sum_le_sum
    intro i _
    exact monotoneFlag ((feas _ _).trans (weak t i))
      (fun e => mark _ _ (le_antisymm (feas i (M t i)) ((weak t i).trans_eq e.symm)))
  have upper : ∀ i, R i + ind (free i)*(w+1) ≤ B (mate i) + ind (¬free i)*h := by
    intro i
    by_cases e : free i
    · obtain ⟨nu,hv,hw,hy⟩ := exposed i e
      simp only [ind, if_pos e, if_neg (not_not.mpr e), one_mul, zero_mul, add_zero]
      apply (Nat.add_le_add_left hw (R i)).trans
      unfold R B
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t _
      have top : flag (q t (mate i)) (y (mate i)) (v (mate i)) = 1 := by
        rcases lt_or_eq_of_le (hy t) with hh|hh
        · exact if_pos (Or.inl hh)
        · exact if_pos (Or.inr ⟨hh.symm,hv⟩)
      rw [top]
      by_cases H : p t i ≤ x i
      · simp [flag,ind,H,nu,not_lt.mpr H]
      · simp [flag,ind,H,nu,lt_of_not_ge H]
    · obtain ⟨eq,hz⟩ := kept i e
      simp only [ind, if_neg e, if_pos e, zero_mul, one_mul, add_zero]
      apply le_trans _ (Nat.add_le_add_left (budget i (mate i)) (B (mate i)))
      unfold R B
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t _
      by_cases H : c i (mate i) < p t i - q t (mate i)
      · unfold flag ind
        simp only [if_pos H]
        split <;> omega
      · have h' : y (mate i) - x i ≤ q t (mate i) - p t i := by linarith
        exact le_trans (monotoneFlag h' (fun _ => hz.mp)) (Nat.le_add_right _ _)
  have S := sum_le_sum (s := univ) (fun i _ => upper i)
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,Equiv.sum_comp mate B] at S
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right lower _).trans S)

#print axioms weakGap

theorem size
    (c : I → I → ℝ) (p q : J → I → ℝ) (owner : I → J)
    (U : I → ℝ) (w cap : ℕ)
    (few : ∀ i, ∑ t, ind (p t i < U i) ≤ w)
    (load : ∀ t, ∑ j, ind (owner j = t) ≤ cap) :
    ∑ i, ∑ j, ind (c i j < U i - q (owner j) j) ≤
      (∑ i, ∑ j, ind (c i j < p (owner j) i - q (owner j) j)) +
      Fintype.card I * (w*cap) := by
  have h : ∀ i, ∑ j, ind (c i j < U i - q (owner j) j) ≤
      (∑ j, ind (c i j < p (owner j) i - q (owner j) j)) + w*cap := by
    intro i
    have len : ∑ j, ind (p (owner j) i < U i) ≤ w * cap := by
      calc
        _ = ∑ j, ∑ t, ind (p t i < U i) * ind (owner j = t) := by
          apply sum_congr rfl
          intro j _
          rw [sum_eq_single (owner j)]
          · simp [ind]
          · intro t _ ht
            simp [ind,Ne.symm ht]
          · simp
        _ ≤ _ := by
          rw [sum_comm]
          apply le_trans _ (Nat.mul_le_mul_right cap (few i))
          rw [sum_mul]
          apply sum_le_sum
          intro t _
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ (load t)
    apply le_trans _ (Nat.add_le_add_left len _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    unfold ind
    split_ifs <;> first | omega | linarith
  have s := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at s
  exact s

#print axioms size

/- The sample costs may include a virtual route which is more expensive than
   a missing true edge.  This supplies the orientation used by weakGap. -/
theorem witness (base prior sampled x y : ℝ)
    (hb : base ≤ sampled)
    (ht : x-y = min sampled prior) : min base prior ≤ x-y := by
  rw [ht]
  exact min_le_min hb le_rfl

/- Strictly active next-level entries are covered by the exception lists
   or the prescribed blue ownership groups. -/
omit [Fintype J] in
theorem covered (c prior U L : ℝ)
    (p q : J → ℝ) (a : J) (ha : q a = L)
    (hc : c < min prior (U - L)) :
    (∃ t, min c prior < p t - q t) ∨ p a < U := by
  have h₁ : c < prior := lt_of_lt_of_le hc (min_le_left _ _)
  have h₂ : c < U-L := lt_of_lt_of_le hc (min_le_right _ _)
  by_cases hs : p a < U
  · exact Or.inr hs
  · left
    refine ⟨a,?_⟩
    rw [min_eq_left h₁.le,ha]
    linarith

/- After deleting every child match that costs strictly more in the
   parent, the entire remaining matching stays tight. The normalization
   constant below is shared by all deleted endpoints. -/
omit [Fintype I] in
theorem liftChild (c : I → I → ℝ) (U L x y : I → ℝ)
    (M : Equiv.Perm I)
    (feas : ∀ i j, x i - y j ≤ min (c i j) (U i - L j))
    (tight : ∀ i, x i - y (M i) = min (c i (M i)) (U i - L (M i)))
    (a : I) (ha : U a - L (M a) < c a (M a)) :
    ∃ k : ℝ, (∀ i, x i - k ≤ U i) ∧ (∀ j, L j ≤ y j - k) ∧
    (∀ i j, (x i - k) - (y j - k) ≤ c i j) ∧
    (∀ i, U i - L (M i) < c i (M i) →
      x i - k = U i ∧ y (M i) - k = L (M i)) ∧
    (∀ i, c i (M i) ≤ U i - L (M i) →
      (x i - k) - (y (M i) - k) = c i (M i)) := by
  have h : ∀ i j, x i - U i ≤ y j - L j := by
    intro i j
    have h' := (feas i j).trans (min_le_right _ _)
    linarith
  have same : x a - U a = y (M a) - L (M a) := by
    have he := (tight a).trans (min_eq_right ha.le)
    linarith
  refine ⟨x a - U a, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    linarith [h i (M a)]
  · intro j
    linarith [h a j]
  · intro i j
    have h' := (feas i j).trans (min_le_left _ _)
    linarith
  · intro i hi
    have he := (tight i).trans (min_eq_right hi.le)
    constructor <;> linarith [h i (M a),h a (M i)]
  · intro i hi
    have he := (tight i).trans (min_eq_left hi)
    linarith

#print axioms witness
#print axioms covered
#print axioms liftChild

/- Universe I is the indexed list of candidates. v is the list of
   accepted sets of strict violations, in reverse chronological order. -/
def count (i : I) (v : List (I → Prop)) : ℕ :=
  (v.map (fun s => ind (s i))).sum

def accepted (D : ℕ) : List (I → Prop) → Prop
  | [] => True
  | s :: v => accepted D v ∧ (∑ i : I, ind (s i) * 2^(count i v)) ≤ D

theorem mass (D : ℕ) (v : List (I → Prop)) (hv : accepted D v) :
    (∑ i : I, 2^(count i v) : ℕ) ≤ Fintype.card I + v.length * D := by
  induction v with
  | nil => simp [count]
  | cons s v ih =>
    rw [accepted] at hv
    have point : ∀ i : I, 2^(count i (s::v)) =
        2^(count i v) + ind (s i) * 2^(count i v) := by
      intro i
      by_cases h : s i
      · simp [count, ind, h, pow_add, two_mul]
      · simp [count, ind, h]
    simp only [point, sum_add_distrib, List.length_cons, Nat.add_mul, one_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (ih hv.1) hv.2

theorem freq (D : ℕ) (v : List (I → Prop)) (hv : accepted D v) (i : I) :
    2^(count i v) ≤ Fintype.card I + v.length * D := by
  apply le_trans _ (mass D v hv)
  exact single_le_sum (f:=fun j => (2:ℕ)^(count j v))
    (fun j _ => Nat.zero_le _) (mem_univ i)

#print axioms mass
#print axioms freq
end RankFour

