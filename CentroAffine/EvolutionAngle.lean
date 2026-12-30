import CentroAffine.EvolutionVariation

/-! # The change of time derivative on p. 1193 -/

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1300000

/-- The angular velocity under the affine parametrization (3.2). -/
def angleRate (p : ℝ) (h : Profile) (x : ℝ) : ℝ :=
  dAff h (fun y => sigma h y ^ (1-3*p/(p+2))) x / ds h x

theorem angle_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {t v : ℝ} {θ : ℝ → ℝ}
    (hd : DifferentiableAt ℝ G.uncurry (t,θ t)) (hθ : HasDerivAt θ v t) :
    HasDerivAt (fun a => G a (θ a))
      (deriv (fun a => G a (θ t)) t + v • deriv (G t) (θ t)) t := by
  have ht : deriv (fun a => G a (θ t)) t = fderiv ℝ G.uncurry (t,θ t) (1,0) :=
    (hd.hasFDerivAt.comp_hasDerivAt t (f := fun a => (a,θ t))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (θ t)))).deriv
  have hx : deriv (G t) (θ t) = fderiv ℝ G.uncurry (t,θ t) (0,1) :=
    (hd.hasFDerivAt.comp_hasDerivAt (θ t) (f := fun a => (t,a))
      ((hasDerivAt_const (θ t) t).prodMk (hasDerivAt_id' (θ t)))).deriv
  apply (hd.hasFDerivAt.comp_hasDerivAt t (f := fun a => (a,θ a))
    ((hasDerivAt_id' t).prodMk hθ)).congr_deriv
  rw [ht,hx,← map_smul,← map_add]
  simp

/-- A quantity evaluated at a moving normal has the material derivative
used in Lemma 3.2. -/
theorem material_deriv {s Q : Family} {p t : ℝ} {θ : ℝ → ℝ}
    (hd : DifferentiableAt ℝ Q.uncurry (t,θ t))
    (hθ : HasDerivAt θ (angleRate p (s t) (θ t)) t) :
    HasDerivAt (fun a => Q a (θ a)) (material p s Q t (θ t)) t := by
  apply (angle_deriv hd hθ).congr_deriv
  rw [smul_eq_mul,material,angleRate,dAff,dAff]
  ring

end CentroAffine
