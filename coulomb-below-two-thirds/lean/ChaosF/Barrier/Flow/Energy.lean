module
public import ChaosF.Barrier.Flow.Regular
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace ChaosF.BarrierProofs
open CoulombCutoff MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace

/-- Squared-radius primitive. This avoids the derivative of the Euclidean norm at
zero: for a linear continuation the primitive is smooth across the origin. -/
noncomputable def bf_potential (k : ℝ→ℝ) (η : ℝ) (x : Pos) : ℝ :=
  (1/2:ℝ)*∫ s in ‖x‖^2..1,k (max η (Real.sqrt s))

theorem bf_radial_coeff_continuous (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r)
    (hk : ∀ x,K x=k ‖x‖ • x) (hK : ChaosF.General.FlowKernel K) (η : ℝ) (hη : 0<η) :
    Continuous (fun s : ℝ=>k (max η (Real.sqrt s))) := by
  obtain ⟨⟨L,hL⟩,_⟩ := bf_regKernel_lip_bound K k hk0 hk hK η hη
  obtain ⟨w,hw⟩ := exists_norm_eq Pos (c:=1) (by norm_num)
  let r (s : ℝ) := max η (Real.sqrt s)
  have hr (s : ℝ) : 0<r s := hη.trans_le (le_max_left _ _)
  have hc : Continuous r := continuous_const.max Real.continuous_sqrt
  have he (s : ℝ) : k (r s)=‖bf_regKernel k η (r s • w)‖/r s := by
    have hn : ‖r s • w‖=r s := by rw [norm_smul,Real.norm_of_nonneg (hr s).le,hw,mul_one]
    have hηr : η≤r s := le_max_left _ _
    rw [bf_regKernel,hn,max_eq_right hηr,norm_smul,Real.norm_of_nonneg (hk0 _),hn]
    field_simp [(hr s).ne']
  change Continuous (fun s=>k (r s))
  simp_rw [he]
  exact ((hL.continuous.comp (hc.smul continuous_const)).norm).div hc (fun s=>(hr s).ne')

theorem bf_potential_deriv (k : ℝ→ℝ) (η : ℝ)
    (hc : Continuous (fun s : ℝ=>k (max η (Real.sqrt s))))
    {x : ℝ→Pos} {v : Pos} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s=>bf_potential k η (x s)) (-inner ℝ (bf_regKernel k η (x t)) v) t := by
  have hi := intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable (‖x t‖^2) 1) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := (hi.comp t hx.norm_sq).const_mul (1/2:ℝ)
  convert hd using 1
  · funext u; simp [bf_potential,Function.comp_def,mul_comm]
  · rw [bf_regKernel,Real.sqrt_sq (norm_nonneg _),real_inner_smul_left];ring

noncomputable def bf_energy {N : ℕ} (k : ℝ→ℝ) (η : ℝ) (Z : Config N) : ℝ :=
  (1/2:ℝ)*∑ i,‖(Z i).2‖^2 +
    ((N:ℝ)⁻¹/2)*∑ i,∑ j,if i=j then 0 else bf_potential k η ((Z i).1-(Z j).1)

theorem bf_force_odd (k : ℝ→ℝ) (η : ℝ) (x : Pos) :
    bf_regKernel k η (-x)=-bf_regKernel k η x := by simp [bf_regKernel]

theorem bf_energy_cancel {N : ℕ} (k : ℝ→ℝ) (η : ℝ) (Z : Config N) :
    ∑ i,inner ℝ (Z i).2 (particleForce (bf_regKernel k η) Z i) =
      ((N:ℝ)⁻¹/2)*∑ i,∑ j,inner ℝ (bf_regKernel k η ((Z i).1-(Z j).1)) ((Z i).2-(Z j).2) := by
  classical
  let H (i j : Fin N) := inner ℝ (bf_regKernel k η ((Z i).1-(Z j).1)) (Z i).2
  have hdiag (i : Fin N) : H i i=0 := by simp [H,bf_regKernel]
  have hkin : ∑ i,inner ℝ (Z i).2 (particleForce (bf_regKernel k η) Z i)=
      (N:ℝ)⁻¹*∑ i,∑ j,H i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [particleForce,real_inner_smul_right,inner_sum]
    congr 1
    rw [←Finset.sum_erase_add _ (H i) (Finset.mem_univ i)]
    simp only [hdiag,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    exact real_inner_comm _ _
  have hswap : ∑ i,∑ j,inner ℝ (bf_regKernel k η ((Z i).1-(Z j).1)) (Z j).2 =
        -(∑ i,∑ j,H i j) := by
    rw [Finset.sum_comm,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (Z j).1-(Z i).1= -((Z i).1-(Z j).1) by abel,bf_force_odd,inner_neg_left]
  rw [hkin]
  simp only [inner_sub_right,Finset.sum_sub_distrib]
  change (N:ℝ)⁻¹*(∑ i,∑ j,H i j)=_
  rw [hswap]
  ring

theorem bf_path_derivs {N : ℕ} {K : Pos→Pos} {Φ : ℝ→Config N→Config N}
    (hΦ : IsFlow (particleField K) Φ) (Z : Config N) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s=>(Φ s Z i).1) (Φ t Z i).2 t ∧
    HasDerivAt (fun s=>(Φ s Z i).2) (particleForce K (Φ t Z) i) t := by
  constructor
  · exact ((ContinuousLinearMap.fst ℝ Pos Pos).comp
        (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) i)).hasFDerivAt.comp_hasDerivAt t (hΦ.deriv Z t)
  · exact ((ContinuousLinearMap.snd ℝ Pos Pos).comp
        (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) i)).hasFDerivAt.comp_hasDerivAt t (hΦ.deriv Z t)

theorem bf_energy_conserved {N : ℕ} (k : ℝ→ℝ) (η : ℝ)
    (hc : Continuous (fun s : ℝ=>k (max η (Real.sqrt s))))
    (Φ : ℝ→Config N→Config N) (hΦ : IsFlow (particleField (bf_regKernel k η)) Φ)
    (Z : Config N) (t : ℝ) : bf_energy k η (Φ t Z)=bf_energy k η Z := by
  classical
  let E (s : ℝ) := bf_energy k η (Φ s Z)
  have hder (s : ℝ) : HasDerivAt E 0 s := by
    have hi (i : Fin N) : HasDerivAt (fun u=>‖(Φ u Z i).2‖^2)
        (2*inner ℝ (Φ s Z i).2 (particleForce (bf_regKernel k η) (Φ s Z) i)) s :=
      (bf_path_derivs hΦ Z i s).2.norm_sq
    have hp (i j : Fin N) : HasDerivAt (fun u=>if i=j then 0 else bf_potential k η ((Φ u Z i).1-(Φ u Z j).1))
        (-inner ℝ (bf_regKernel k η ((Φ s Z i).1-(Φ s Z j).1)) ((Φ s Z i).2-(Φ s Z j).2)) s := by
      by_cases he : i=j
      · subst j
        simpa [bf_regKernel] using (hasDerivAt_const s (0:ℝ))
      · simp only [if_neg he]
        exact bf_potential_deriv k η hc ((bf_path_derivs hΦ Z i s).1.sub (bf_path_derivs hΦ Z j s).1)
    have hkin := (HasDerivAt.sum (fun i (_ : i∈Finset.univ)=>hi i)).const_mul (1/2:ℝ)
    have hpot := (HasDerivAt.sum (fun i (_ : i∈Finset.univ)=>HasDerivAt.sum (fun j (_ : j∈Finset.univ)=>hp i j))).const_mul ((N:ℝ)⁻¹/2)
    have h := hkin.add hpot
    convert h using 1
    · funext u; simp only [E,bf_energy,Pi.add_apply,Finset.sum_apply]
    · rw [←Finset.mul_sum]
      simp_rw [Finset.sum_neg_distrib]
      have hcancel := bf_energy_cancel k η (Φ s Z)
      linarith
  have hE : ∀ s,deriv E s=0 := fun s=>(hder s).deriv
  have hEq : E t=E 0 := by
    exact is_const_of_deriv_eq_zero (fun s=>(hder s).differentiableAt) hE _ _
  simpa [E,hΦ.zero] using hEq

end ChaosF.BarrierProofs
