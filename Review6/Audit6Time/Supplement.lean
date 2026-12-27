import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Independent local lemmas. The hypotheses are not theorems about an implementation. -/
namespace TimeAudit
noncomputable section

-- a=t-h_p, z=X-p_x, b=p_y.  Avoid division in the squared equation.
theorem inverse (a z y b : ℝ) (ha : 0 < a)
    (eq : 2*a*(y-b) = a^2-z^2) :
    0 < a+b-y ∧ (a+b-y)^2 = z^2+(y-b)^2 := by
  constructor
  · apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith [sq_nonneg z, sq_pos_of_pos ha]
  · nlinarith

-- d=h_p-h_q, b=p_y-q_y, e=p_x-q_x, u=X-p_x.
-- LHS is 2*d*a*(a+d)*(g_p-g_q). RHS completes the square.
theorem gap (a d b e u : ℝ) :
    d * (a*(a+d)*(2*b-d) - (a+d)*u^2 + a*(u+e)^2) =
    a*(a+d)*(e^2+b^2-(d-b)^2) - (d*u-a*e)^2 := by ring

-- Cross-multiplied strict convexity of the vertical velocities at three slopes.
theorem triple (l m r : ℝ) (hl : l < m) (hr : m < r) :
    (r-l)*(1+m^2) < (r-m)*(1+l^2)+(m-l)*(1+r^2) := by
  have h := mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr))
    (sub_pos.mpr (lt_trans hl hr))
  linarith

theorem exponents (b t a : ℝ) (hb : 0 ≤ b) (h : b ≤ 1/5)
    (ht : t = 3/10 + b/2) (ha : a = 3/2 - b/2) :
    t+a = 9/5 ∧ 1+2*t ≤ 9/5 ∧ 2+1/5-t = 2-(1/10+b/2) ∧
    t ≤ (1-b)/2 ∧ a ≤ 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem budget :
    (9/5:ℚ) + 1/(5*2^8) + 2/512 + 1/1024 = 1849/1024 ∧
    (289/160:ℚ) - 1849/1024 = 3/5120 ∧
    (29/16:ℚ) - 289/160 = 1/160 ∧
    (2:ℚ)-29/16 = 3/16 := by norm_num

theorem robust (s d : ℝ) (hs : 1 ≤ s) (b : ℝ) (hb : s*b = 2*s-2+d) :
    s+(s+1)*(d+b) < 2-d ↔ d*(s^2+3*s+1) < 2*s+2-3*s^2 := by
  have hp : 0 < s := by linarith
  rw [← mul_lt_mul_iff_right₀ hp]
  have h := congrArg (fun x : ℝ => (s+1)*x) hb
  dsimp at h
  constructor <;> intro he <;> linarith only [h,he]

end
#print axioms inverse
#print axioms gap
#print axioms triple
#print axioms exponents
#print axioms budget
#print axioms robust
end TimeAudit
