module

public import RieszChaos.ProofsB.Mid.MidVelocityCutoff
public import RieszChaos.ProofsB.Mid.MidAnnulusImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set
set_option backward.isDefEq.respectTransparency false

/-- Spatial annulus as difference of actual regularised kernels. -/
noncomputable def midAnnulusSpace (α : ℝ) (χ : ℝ→ℝ) (c B : ℝ) (Y : Pos) : Pos :=
  regularisedKernel α χ c Y - regularisedKernel α χ B Y

theorem mid_annulus_space_eq {α c B : ℝ} {χ : ℝ→ℝ} (hc : 0<c) (hB : c≤B) (Y : Pos) :
    midAnnulusSpace α χ c B Y = (χ (‖Y‖/B)-χ (‖Y‖/c)) • rieszKernel α Y := by
  unfold midAnnulusSpace
  rw [regularisedKernel_of_pos hc,regularisedKernel_of_pos (hc.trans_le hB),←sub_smul]
  congr 1
  ring

theorem mid_annulus_space_norm {α c B : ℝ} {χ : ℝ→ℝ} (hα : 0≤α) (hχ : SmoothCutoff χ)
    (hc : 0<c) (hB : c≤B) (Y : Pos) :
    ‖midAnnulusSpace α χ c B Y‖≤c^(-α) := by
  by_cases hY : c≤‖Y‖
  · have hy0 : 0<‖Y‖ := hc.trans_le hY
    have hB0 : 0<B := hc.trans_le hB
    have H := hχ.mono (show 0≤‖Y‖/B by positivity) (div_le_div_of_nonneg_left (norm_nonneg _) hc hB)
    have hb := hχ.mem_Icc (show 0≤‖Y‖/B by positivity)
    have hcc := hχ.mem_Icc (show 0≤‖Y‖/c by positivity)
    rw [mid_annulus_space_eq hc hB,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr H),
      norm_rieszKernel α (norm_pos_iff.mp hy0)]
    exact (mul_le_of_le_one_left (by positivity) (by linarith [hb.2,hcc.1])).trans
      (Real.rpow_le_rpow_of_nonpos hc hY (neg_nonpos.mpr hα))
  · rw [midAnnulusSpace,rk_regKernel_eq_zero_of_norm_le hχ hc (le_of_not_ge hY),
      rk_regKernel_eq_zero_of_norm_le hχ (hc.trans_le hB) ((le_of_not_ge hY).trans hB),sub_self,norm_zero]
    positivity

theorem mid_annulus_raw_factor {α c B ν : ℝ} {χ : ℝ→ℝ} (hc : 0<c) (hB : c≤B) (z z' : Phase) :
    midAnnulusRaw α χ c B ν z z'=
      (1-χ (‖z.2-z'.2‖/ν)) • midAnnulusSpace α χ c B (z.1-z'.1) := by
  rw [midAnnulusRaw,mid_annulus_space_eq hc hB,smul_smul,mul_comm]

/-- Exact finite difference of the physical annulus. The spatial term is
active on the original relative speed ν and enlarged inner shell c/2;
the velocity term uses the uniform c^-α force and ν^-1 cutoff slope. -/
theorem mid_annulus_raw_difference {α : ℝ} (hα : 1<α) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ z z' q q' : Phase,
      ‖(q.1-q'.1)-(z.1-z'.1)‖≤c/2 →
      ‖midAnnulusRaw α χ c B ν q q'-midAnnulusRaw α χ c B ν z z'‖≤
        (if c/2≤‖z.1-z'.1‖ ∧ ν≤‖z.2-z'.2‖
          then C*‖z.1-z'.1‖^(-(1+α))*‖(q.1-q'.1)-(z.1-z'.1)‖ else 0) +
        C*c^(-α)/ν*‖(q.2-q'.2)-(z.2-z'.2)‖ := by
  obtain ⟨D,hD,H⟩ := mid_regKernel_local_difference hα hχ
  obtain ⟨M,hM,HM⟩ := mid_velocity_cutoff_difference hχ
  let C := max (2*D) M
  have hC : 0≤C := le_trans hM (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro c B ν hc hB hν z z' q q' hq
  let X := z.1-z'.1
  let X' := q.1-q'.1
  let W := z.2-z'.2
  let W' := q.2-q'.2
  let F := midAnnulusSpace α χ c B
  let a := 1-χ (‖W‖/ν)
  let a' := 1-χ (‖W'‖/ν)
  have ha0 : 0≤a := sub_nonneg.mpr (hχ.le_one (by positivity))
  have ha1 : a≤1 := by unfold a; linarith [hχ.nonneg (show 0≤‖W‖/ν by positivity)]
  have hspace : ‖F X'-F X‖≤ if c/2≤‖X‖ then
      C*‖X‖^(-(1+α))*‖X'-X‖ else 0 := by
    have h1 := H c c hc le_rfl X X' hq
    have h2 := H c B hc hB X X' hq
    unfold F midAnnulusSpace
    rw [show regularisedKernel α χ c X'-regularisedKernel α χ B X'-
      (regularisedKernel α χ c X-regularisedKernel α χ B X)=
      (regularisedKernel α χ c X'-regularisedKernel α χ c X)-
      (regularisedKernel α χ B X'-regularisedKernel α χ B X) by abel]
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    split_ifs
    · have hC' : 2*D≤C := le_max_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hC' (show 0≤‖X‖^(-(1+α))*‖X'-X‖ by positivity)]
    · norm_num
  have hsp : ‖a • (F X'-F X)‖≤
      if c/2≤‖X‖ ∧ ν≤‖W‖ then C*‖X‖^(-(1+α))*‖X'-X‖ else 0 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha0]
    by_cases hW : ν≤‖W‖
    · simp only [hW,and_true]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hspace
    · have hzero : a=0 := by unfold a; rw [hχ.eq_one _ (by positivity) ((div_le_iff₀ hν).mpr (by linarith)),sub_self]
      simp [hzero,hW]
  have hv : ‖(a'-a) • F X'‖≤C*c^(-α)/ν*‖W'-W‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    have hdiff : |a'-a|≤M/ν*‖W'-W‖ := by
      unfold a' a
      rw [show (1-χ (‖W'‖/ν))-(1-χ (‖W‖/ν))=-(χ (‖W'‖/ν)-χ (‖W‖/ν)) by ring,abs_neg]
      exact HM ν hν W W'
    refine (mul_le_mul hdiff (mid_annulus_space_norm (by linarith) hχ hc hB X') (norm_nonneg _) (by positivity)).trans ?_
    have hCM : M≤C := le_max_right _ _
    have hh := mul_le_mul_of_nonneg_right hCM (show 0≤c^(-α)/ν*‖W'-W‖ by positivity)
    convert hh using 1 <;> ring
  rw [mid_annulus_raw_factor hc hB,mid_annulus_raw_factor hc hB]
  change ‖a' • F X'-a • F X‖≤_
  rw [show a' • F X'-a • F X=(a'-a) • F X'+a • (F X'-F X) by rw [smul_sub,←add_sub_assoc,←add_smul,sub_add_cancel]]
  exact (norm_add_le _ _).trans ((add_le_add hv hsp).trans_eq (add_comm _ _))

end RieszChaos.ProofsB
