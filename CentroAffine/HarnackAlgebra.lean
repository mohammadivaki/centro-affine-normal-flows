import CentroAffine.Base

/-! # Elimination of Q in Lemma 2.2 and evolution of the Harnack quantity

Here f denotes the positive speed. Powers of f keep the powers of the
support and radius grouped throughout the calculations.
-/

noncomputable section
namespace CentroAffine.Harnack
set_option maxHeartbeats 1800000

def α (p : ℝ) : ℝ := -(p/(p+2))
def b (a : ℝ) : ℝ := 1+3*a
def k (a : ℝ) : ℝ := a/(a-1)
def C (a : ℝ) : ℝ := (3*a+1)*(3*a+2) - (a-1)*(3*a+1)^2/a
def D (a : ℝ) : ℝ := -3*(3*a+1) + 2*(a-1)*(3*a+1)/a

def P (p : ℝ) (u : Profile) (x : ℝ) : ℝ :=
  b (α p) * speed p u x ^ 2 / u x + α p * speed p u x * r (speed p u) x / r u x

def R (p start : ℝ) (s : Family) (t x : ℝ) : ℝ :=
  (t-start)*P p (s t) x - k (α p)*speed p (s t) x

def evolution (a f s ρ z w : ℝ) : ℝ :=
  -a*f*w/ρ + C a*f^3/s^2 + D a*f*z/s - (a-1)/a*z^2/f

def coeff (a f s ρ z : ℝ) : ℝ :=
  -a*f/ρ - (a-1)/a*z/f + D a*f/s

variable {p a f s ρ z q w t : ℝ}

theorem alpha_neg (hp : 1 ≤ p) : α p < 0 :=
  neg_neg_of_pos (div_pos (by linarith) (by linarith))

theorem alpha_bound (hp : 1 ≤ p) : α p ≤ -(1/3:ℝ) := by
  unfold α
  apply neg_le_neg
  rw [le_div_iff₀ (by linarith : 0 < p+2)]
  linarith

theorem k_pos (ha : a < 0) : 0 < k a :=
  div_pos_of_neg_of_neg ha (by linarith)

theorem exponent (hp : 1 ≤ p) : k (α p) = p/(2*p+2) := by
  unfold k α
  have hp₂ : 0 < p+2 := by linarith
  have hq : 0 < 2*p+2 := by linarith
  have := alpha_neg hp
  unfold α at this
  have hn : -(p/(p+2))-1 ≠ 0 := by linarith
  rw [div_eq_div_iff hn hq.ne']
  field_simp
  ring

/-- Substitution from (2.2) in the time derivative of P. -/
theorem eliminate (ha : a < 0) (hf : 0 < f) (hs : 0 < s) (hr : 0 < ρ)
    (hz : z = b a*f^2/s + a*f*q/ρ) :
    -(1+3*a)*(1+6*a)*f^3/s^2 - 3*a*(1+3*a)*f^2*q/(s*ρ)
      - a*(a-1)*f*q^2/ρ^2 - a*f*w/ρ = evolution a f s ρ z w := by
  rw [hz]
  unfold evolution C D b
  field_simp [ha.ne]
  ring

/-- The two terms with coefficients k b and k D have the same factor f²/s. -/
theorem R_identity (ha : a < 0) (hf : 0 < f) (hs : 0 < s) (hr : 0 < ρ)
    (hz : z = b a*f^2/s + a*f*q/ρ) :
    z + t*evolution a f s ρ z w + k a*z =
      -a*f/ρ*(t*(w-z) - k a*(q-f)) +
      coeff a f s ρ z * (t*z - k a*f) +
      k a*(b a + D a)*f^2/s + t*C a*f^3/s^2 := by
  have ha' : a - 1 ≠ 0 := by linarith
  have hq : a*f*q/ρ = z - b a*f^2/s := by linarith
  calc
    _ = -a*f/ρ*(t*(w-z) - k a*(q-f)) +
        coeff a f s ρ z * (t*z - k a*f) +
        k a*(z-a*f*q/ρ) + k a*D a*f^2/s + t*C a*f^3/s^2 := by
      unfold evolution coeff k
      field_simp [ha.ne,ha']
      ring
    _ = _ := by rw [hq]; ring

theorem sign_C (ha : a ≤ -(1/3:ℝ)) : C a ≤ 0 := by
  have han : a < 0 := by linarith
  have he : C a = (3*a+1) * ((4*a+1)/a) := by
    unfold C
    field_simp [han.ne]
    ring
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (div_nonneg_of_nonpos (by linarith) han.le)

theorem sign_D (ha : a ≤ -(1/3:ℝ)) : k a * (b a+D a) ≤ 0 := by
  have han : a < 0 := by linarith
  have hn : a-1 < 0 := by linarith
  have he : k a * (b a+D a) = -2*(1+3*a)/(a-1) := by
    unfold k b D
    field_simp [han.ne,hn.ne]
    ring
  rw [he]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith) hn.le

theorem at_maximum (ha : a ≤ -(1/3:ℝ)) (hf : 0 < f) (hs : 0 < s)
    (hr : 0 < ρ) (ht : 0 ≤ t) (hz : z = b a*f^2/s + a*f*q/ρ)
    (hx : t*(w-z) - k a*(q-f) ≤ 0) :
    z + t*evolution a f s ρ z w + k a*z ≤
      coeff a f s ρ z * (t*z - k a*f) := by
  have han : a < 0 := by linarith
  rw [R_identity han hf hs hr hz]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_nonneg (neg_nonneg.mpr han.le) hf.le) hr.le) hx
  have h₂ := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sign_D ha) (sq_nonneg f)) hs.le
  have h₃ := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ht (sign_C ha)) (pow_nonneg hf.le 3)) (sq_nonneg s)
  linarith only [h₁,h₂,h₃]

end CentroAffine.Harnack
