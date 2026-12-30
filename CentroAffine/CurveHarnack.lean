import CentroAffine.CurveRegular
import CentroAffine.Harnack

/-! # The Harnack estimate for (1.1) on an open interval of positive times -/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open UnifiedFlow.Polar (Body)
open GaussFlow.Circle (u)
namespace CentroAffine.EmbeddedMotionOn
open CentroAffine.Geometry (Direction Space)

variable {p t T : ℝ} {I : Set ℝ} {K : ℝ → Body 1} {X : ℝ → C(Direction,Space)}
    {ν : ℝ → Direction → Direction}

theorem slice (F : EmbeddedMotionOn p I K X ν) (ht : t ∈ I) :
    Harnack.Slice p (angular K) t := by
  have hP : Planar (angular K t) := ⟨K t,F.symmetric t ht,rfl⟩
  refine ⟨F.smooth_support ht,hP.oval,fun x => ?_⟩
  obtain ⟨i,hi⟩ := F.onto ht (u x)
  have hc : ⟪X t i,(u x).val⟫ = (K t).h (u x) := by
    rw [show X t i = (K t).X (ν t i) from
      (K t).smooth.isC2Plus.eq_gradient_innerSupportFun_of_isOuterNormal (F.outer t ht i),
      hi,Body.X_normal]
  have hs : DifferentiableAt ℝ (fun v => angular K v x) t :=
    ((F.smooth_support ht x).differentiableAt (by simp)).comp t (f := fun v => (v,x))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hm : IsLocalMin (fun v => angular K v x - ⟪X v i,(u x).val⟫) t := by
    change ∀ᶠ v in 𝓝 t, angular K t x - ⟪X t i,(u x).val⟫ ≤ angular K v x - ⟪X v i,(u x).val⟫
    filter_upwards [F.domain.mem_nhds ht] with v hv
    rw [hc,show angular K t x = (K t).h (u x) from rfl,sub_self,sub_nonneg]
    exact ConvexBody.inner_le_innerSupportFun _ (F.outer v hv i).mem
  have h := (F.velocity t ht i).inner ℝ (hasDerivAt_const t (u x).val)
  rw [hi,hc,normalSpeed_eq,inner_zero_right,zero_add,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] at h
  exact hs.hasDerivAt.congr_deriv (sub_eq_zero.mp
    (hm.hasDerivAt_eq_zero (hs.hasDerivAt.fun_sub h)))

/-- The proposition in §2 for smooth geometric solutions on (0,T). -/
theorem harnack (F : EmbeddedMotionOn p (Ioo 0 T) K X ν) (hp : 1 ≤ p)
    (ht : t ∈ Ioo 0 T) (x : ℝ) :
    0 ≤ deriv (fun v => speed p (angular K v) x * v ^ (p/(2*p+2))) t :=
  CentroAffine.harnack hp ht.1
    (fun _ hv => F.slice ⟨hv.1,hv.2.trans_lt ht.2⟩) x

end CentroAffine.EmbeddedMotionOn
