module
public import ChaosF.Barrier.Flow.Kernel
public import RepulsiveChaos.Infra.Flow.Regular
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section
namespace ChaosF.BarrierProofs
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal

/-- Continue the scalar radial coefficient linearly inside radius η. -/
noncomputable def bf_regKernel (k : ℝ→ℝ) (η : ℝ) (x : Pos) : Pos :=
  k (max η ‖x‖) • x

theorem bf_regKernel_agree (K : Pos→Pos) (k : ℝ→ℝ)
    (hk : ∀ x,K x=k ‖x‖ • x) (η : ℝ) (x : Pos) (hx : η≤‖x‖) :
    bf_regKernel k η x=K x := by simp [bf_regKernel,max_eq_right hx,hk]

theorem bf_amplitude (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r) (hk : ∀ x,K x=k ‖x‖ • x)
    (hK : ChaosF.General.FlowKernel K) (η : ℝ) (hη : 0<η) :
    (∃ B : ℝ,0≤B∧∀ r≥η,0≤k r*r∧k r*r≤B) ∧
    (∃ L : ℝ,0≤L∧∀ r s,η≤r→η≤s→|k r*r-k s*s|≤L*|r-s|) := by
  obtain ⟨w,hw⟩ := exists_norm_eq Pos (c:=1) (by norm_num)
  have hn (r : ℝ) (hr : η≤r) : ‖r • w‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hη.trans_le hr).le,hw,mul_one]
  have hKw (r : ℝ) (hr : η≤r) : K (r • w)=(k r*r) • w := by rw [hk,hn r hr,smul_smul]
  obtain ⟨B,hB⟩ := hK.bounded_away η hη
  obtain ⟨L,hL0,hL⟩ := hK.lipschitz_away η hη
  constructor
  · refine ⟨max B 0,le_max_right _ _,fun r hr=>⟨mul_nonneg (hk0 r) (hη.trans_le hr).le,?_⟩⟩
    have h := hB (r • w) (by rw [hn r hr]; exact hr)
    rw [hKw r hr,norm_smul,Real.norm_of_nonneg (mul_nonneg (hk0 r) (hη.trans_le hr).le),hw,mul_one] at h
    exact h.trans (le_max_left _ _)
  · refine ⟨L,hL0,fun r s hr hs=>?_⟩
    have h := hL (r • w) (s • w) (by rw [hn r hr];exact hr) (by rw [hn s hs];exact hs)
    rw [hKw r hr,hKw s hs,←sub_smul,←sub_smul,norm_smul,norm_smul,hw,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact h

theorem bf_clipped_unit_bound (η : ℝ) (hη : 0<η) (x : Pos) : ‖(max η ‖x‖)⁻¹ • x‖≤1 := by
  have hp : 0<max η ‖x‖ := hη.trans_le (le_max_left _ _)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_eq_div]
  exact (div_le_one hp).mpr (le_max_right _ _)

theorem bf_maxnorm_secant (η : ℝ) (x y : Pos) : |max η ‖x‖-max η ‖y‖|≤‖x-y‖ := by
  have h := ((lipschitzWith_one_norm (E:=Pos)).max_const η).dist_le_mul x y
  simpa [Real.dist_eq,dist_eq_norm,max_comm] using h

theorem bf_clipped_unit_lip (η : ℝ) (hη : 0<η) (x y : Pos) :
    ‖(max η ‖x‖)⁻¹ • x-(max η ‖y‖)⁻¹ • y‖≤(2/η)*‖x-y‖ := by
  let r := max η ‖x‖
  let s := max η ‖y‖
  have hr : 0<r := hη.trans_le (le_max_left _ _)
  have hs : 0<s := hη.trans_le (le_max_left _ _)
  have hnr : ‖x‖≤r := le_max_right _ _
  have hns : ‖y‖≤s := le_max_right _ _
  have hrη : η≤r := le_max_left _ _
  have hsr : |r-s|≤‖x-y‖ := bf_maxnorm_secant η x y
  change ‖r⁻¹ • x-s⁻¹ • y‖≤_
  have he : r⁻¹ • x-s⁻¹ • y = r⁻¹ • (x-y)+(r⁻¹-s⁻¹) • y := by module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  have hInv : |r⁻¹-s⁻¹|=|r-s|/(r*s) := by
    rw [show r⁻¹-s⁻¹=(s-r)/(r*s) by field_simp,abs_div,abs_of_nonneg (mul_nonneg hr.le hs.le),abs_sub_comm]
  rw [hInv]
  have h1 : |r-s|/(r*s)*‖y‖≤|r-s|/r := calc
    _≤|r-s|/(r*s)*s := mul_le_mul_of_nonneg_left hns (by positivity)
    _=_ := by field_simp
  have h2 : |r-s|/r≤‖x-y‖/r := div_le_div_of_nonneg_right hsr hr.le
  have h3 : ‖x-y‖/r≤‖x-y‖/η := div_le_div_of_nonneg_left (norm_nonneg _) hη hrη
  rw [inv_mul_eq_div]
  calc _≤‖x-y‖/η+‖x-y‖/η := add_le_add h3 (h1.trans (h2.trans h3))
    _=_ := by ring

theorem bf_regKernel_lip_bound (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r) (hk : ∀ x,K x=k ‖x‖ • x)
    (hK : ChaosF.General.FlowKernel K) (η : ℝ) (hη : 0<η) :
    (∃ L : NNReal,LipschitzWith L (bf_regKernel k η)) ∧
      (∃ B : ℝ,0≤B∧∀ x,‖bf_regKernel k η x‖≤B) := by
  obtain ⟨⟨B,hB0,hB⟩,⟨L,hL0,hL⟩⟩ := bf_amplitude K k hk0 hk hK η hη
  let a (x : Pos) := k (max η ‖x‖)*max η ‖x‖
  let u (x : Pos) := (max η ‖x‖)⁻¹ • x
  have he (x : Pos) : bf_regKernel k η x=a x • u x := by
    unfold bf_regKernel a u
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ (hη.trans_le (le_max_left _ _)).ne',mul_one]
  have ha (x : Pos) : 0≤a x∧a x≤B := hB _ (le_max_left _ _)
  have hu (x : Pos) : ‖u x‖≤1 := bf_clipped_unit_bound η hη x
  refine ⟨⟨(L+B*(2/η)).toNNReal,LipschitzWith.of_dist_le_mul fun x y=>?_⟩,⟨B,hB0,fun x=>?_⟩⟩
  · rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity),he,he]
    have he' : a x • u x-a y • u y=(a x-a y) • u x+a y • (u x-u y) := by module
    rw [he']
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    have h1 : |a x-a y|≤L*‖x-y‖ := (hL _ _ (le_max_left _ _) (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left (bf_maxnorm_secant η x y) hL0)
    have h2 : |a y|≤B := by rw [abs_of_nonneg (ha y).1];exact (ha y).2
    have hu2 : ‖u x-u y‖≤(2/η)*‖x-y‖ := bf_clipped_unit_lip η hη x y
    calc _≤(L*‖x-y‖)*1+B*((2/η)*‖x-y‖) := add_le_add
          (mul_le_mul h1 (hu x) (norm_nonneg _) (by positivity))
          (mul_le_mul h2 hu2 (norm_nonneg _) hB0)
      _=_ := by ring
  · rw [he,norm_smul,Real.norm_of_nonneg (ha x).1]
    exact (mul_le_mul (ha x).2 (hu x) (norm_nonneg _) hB0).trans_eq (mul_one B)


/-- Generic Liouville step: same Hamiltonian split as the checked Part D regular-flow proof. -/
theorem bf_regular_volume {N : ℕ} {K : Pos → Pos} {L : NNReal} (hK : LipschitzWith L K)
    {Φ : ℝ → Config N → Config N} (hΦ : IsFlow (CoulombCutoff.particleField K) Φ) (t : ℝ) :
    MeasurePreserving (Φ t) (volume : Measure (Config N)) volume := by
  set e := MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N) with he
  have hmp : MeasurePreserving e (volume : Measure (Config N))
      (volume : Measure ((Fin N → Pos) × (Fin N → Pos))) :=
    measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) (fun _ => volume) (fun _ => volume)
  set G : ℝ → (Fin N → Pos) → (Fin N → Pos) := fun _ => particleForceX K with hGdef
  have hGL : ∀ r, LipschitzWith (1+2*L) (G r) := fun r =>
    LipschitzWith.of_dist_le_mul fun X X' => by
      rw [dist_eq_norm,dist_eq_norm]
      have h := (RepulsiveChaos.regular_particleField_lip (N:=N) hK).norm_sub_le (fun j => (X j,0)) (fun j => (X' j,0))
      refine le_trans ?_ (h.trans ?_)
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
        exact (norm_snd_le (CoulombCutoff.particleField K (fun j => (X j,0)) i -
          CoulombCutoff.particleField K (fun j => (X' j,0)) i)).trans
          (norm_le_pi_norm (CoulombCutoff.particleField K (fun j => (X j,0)) -
          CoulombCutoff.particleField K (fun j => (X' j,0))) i)
      · gcongr
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro i
        simpa [Prod.norm_def] using norm_le_pi_norm (X-X') i
  have hcont : Continuous (fun p : ℝ × (Fin N → Pos) => G p.1 p.2) :=
    (hGL 0).continuous.comp continuous_snd
  set Ψ : ℝ → ℝ → (Fin N → Pos) × (Fin N → Pos) → (Fin N → Pos) × (Fin N → Pos) :=
    fun a b x => e (Φ (a - b) (e.symm x)) with hΨ
  have hfl : IsTimeDepFlow (hamField G) Ψ := by
    refine ⟨fun a x => ?_, fun b x a => ?_⟩
    · simp [hΨ, hΦ.zero]
    · have h1 := ((hΦ.deriv (e.symm x) (a - b)).comp_sub_const a b)
      have h2 := (splitCLM N).hasFDerivAt.comp_hasDerivAt a h1
      convert h2 using 1
      · rfl
      show hamField G a (e (Φ (a - b) (e.symm x))) = _
      generalize Φ (a - b) (e.symm x) = Z
      refine Prod.ext ?_ ?_
      · rfl
      · funext i; rfl
  have hM := hamFlow_measurePreserving hcont hGL hfl t 0
  have hmp' : MeasurePreserving e.symm (volume : Measure ((Fin N → Pos) × (Fin N → Pos)))
      (volume : Measure (Config N)) := hmp.symm e
  have := (hmp'.comp hM).comp hmp
  convert this using 1
  funext Z
  simp [hΨ]

theorem bf_regular_flow_exists (K : Pos→Pos) (k : ℝ→ℝ) (hk0 : ∀ r,0≤k r) (hk : ∀ x,K x=k ‖x‖ • x)
    (hK : ChaosF.General.FlowKernel K) (η : ℝ) (hη : 0<η) (N : ℕ) :
    ∃ Φ : ℝ→Config N→Config N, IsFlow (particleField (bf_regKernel k η)) Φ ∧
      Continuous (fun p : ℝ×Config N=>Φ p.1 p.2) ∧
      (∀ s t Z,Φ s (Φ t Z)=Φ (s+t) Z) ∧ ∀ t,MeasurePreserving (Φ t) volume volume := by
  obtain ⟨⟨L,hL⟩,_⟩ := bf_regKernel_lip_bound K k hk0 hk hK η hη
  have hLip := RepulsiveChaos.regular_particleField_lip (N:=N) hL
  obtain ⟨Φ,hΦ⟩ := exists_flow_of_lipschitz hLip
  refine ⟨Φ,hΦ,continuous_flow hLip hΦ,?_,bf_regular_volume hL hΦ⟩
  intro s t Z
  have h1 : HasDerivAt (fun r=>Φ r (Φ t Z)) (particleField (bf_regKernel k η) (Φ s (Φ t Z))) s := hΦ.deriv _ _
  have hshift (r : ℝ) : HasDerivAt (fun q=>Φ (q+t) Z) (particleField (bf_regKernel k η) (Φ (r+t) Z)) r :=
    (hΦ.deriv Z (r+t)).comp_add_const r t
  have h := timedep_dist_le (F:=fun _=>particleField (bf_regKernel k η)) (fun _=>hLip)
    (fun r=>hΦ.deriv (Φ t Z) r) hshift 0 s
  simp only [hΦ.zero,zero_add,dist_self,zero_mul] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

end ChaosF.BarrierProofs
