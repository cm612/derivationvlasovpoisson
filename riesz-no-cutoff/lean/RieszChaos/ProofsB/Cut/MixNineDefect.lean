module

public import RieszChaos.ProofsB.Cut.MixNineGradient
public import RieszChaos.ProofsB.Cut.MixJetZChord
public import RieszChaos.ProofsB.Cut.MixDASecondRows
public import RieszChaos.ProofsB.Cut.DefectMixture
public import RieszChaos.ProofsB.Cut.SubMixtureResidualCanonical

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_mix_nine_defect (D : CutTrial) (a : MidScales) {N : ℕ} (s : ℝ) (X : Config N) : ℝ :=
  cut_sub_mix_raw_residual D a s X - midPhysicalE2Density D.α D.T (D.F N) D.flow.Φ D.χ a s X

def cut_mix_nine_A_derivative_meas (D : CutTrial) : Prop :=
  ∀ {N : ℕ}, 1≤N→∀ {c B ν L s : ℝ},0<c→c≤B→0<ν→0≤L→L≤1→s∈Icc 0 D.T →
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    Measurable (Function.uncurry A) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>A (q.1.1,v) q.2) q.1.2) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>A q.1 (q.2.1,v)) q.2.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem cut_mix_nine_defect_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N,D.a N=velocityScore (D.F N)) (hα2 : D.α≤2)
    (hAm : cut_mix_nine_A_derivative_meas D)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α) {η : ℝ} (hη : 0<η) :
    ∃ C ≥ 0,∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
      let V := cut_mix_nine_defect D (sc z) (N:=N) s
      Integrable V (productLaw (D.F N) s N) ∧
        configL1Norm (D.F N) s V≤C*(N:ℝ)^η*(midD (sc z) N/(sc z).h N) := by
  obtain ⟨C₁,hC₁,H₁⟩ := cut_mix_impulse_derivative_rows D hm hα2
  obtain ⟨C₂,hC₂,H₂⟩ := cut_DA_second_impulse_rows D hm hα2
  obtain ⟨E,hE,HE⟩ := cut_defect_mixture_residual D hm
  obtain ⟨Cp,hCp,HP⟩ := cut_mix_nine_gradient D hm ha hα2 hsc hdα hη
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc (η:=1) one_pos
  have Hscale := mid_physical_scales_eventually hsc
  refine ⟨E*Cp*((Cj+1)*(C₁+C₂)+4),by positivity,?_⟩
  filter_upwards [HP,HJ,Hscale,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)]
    with N hp hj ha' hb hn z hz s hs V
  let a := sc z
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := ha' z hz
  obtain ⟨hB,_,_,_,_,hBL,_,hν1,_⟩ := hb z hz
  have hd : 0≤a.d := hsc.d_nonneg z hz
  let p := shlP D.T (a.h N) D.α D.χ (a.r N) (D.F N) D.flow.Φ s
  let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let F := micTriDrift D.T (a.h N) (shellSymmetrisedKernel D.α D.χ (a.r N) (D.F N)) D.flow.Φ s
  let U (i k : Phase) := (a.L N)⁻¹ • n2LU D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ i k
  let R := centredKernel D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) D.flow.Φ s s
  let w : ℝ→ℝ := fun u=>1-u/a.L N
  have hwm : Measurable w := (continuous_const.sub (continuous_id.div_const _)).measurable
  have hwb (u : ℝ) (hu : u∈Icc 0 (a.L N)) : |w u|≤1 := by
    have h0 := div_nonneg hu.1 hL.le
    have h1 := (div_le_one hL).mpr hu.2
    dsimp [w]
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨hA0m,hA₁m,hA₂m⟩ := hAm hn hc hcB hν hL.le hL1 hs
  let J : ℝ := shellJ (a.B N) (a.c N)+1
  let B := Cp*(N:ℝ)^η*midD a N
  let J₁ := C₁*J*(a.L N)^2*a.B N^a.d
  let J₂ := C₂*J*(a.L N)^2*a.B N^a.d
  have hJ : 0≤J := by unfold J; positivity
  have hB₀ : 0≤B := by unfold B midD; positivity
  have hJ₁ : 0≤J₁ := by unfold J₁; positivity
  have hJ₂ : 0≤J₂ := by unfold J₂; positivity
  have hg := hp z hz s hs false
  have hh' := hp z hz s hs true
  have hrow₁ (i : Phase) := H₁ N hn s hs _ hL hL1 _ _ _ a.d hc hcB hBL hν hν1 hd (hdα z hz) w hwm hwb i
  have hrow₂ (i : Phase) := H₂ N hn s hs _ hL hL1 _ _ _ a.d hc hcB hBL hν hν1 hd (hdα z hz) w hwm hwb i
  have H := HE N hn s hs p A F U R B B J₁ J₂ hB₀ hB₀ hJ₁ hJ₂
    hg.1 hh'.1 hA0m hA₁m hA₂m hg.2 hh'.2
    (by
      intro i
      let Z (u : Phase) := ‖fderiv ℝ (fun v : Pos=>A (i.1,v) u) i.2‖
      have h := hrow₁ i
      have hI : Integrable Z (vlasovMeasure (D.F N) s) := h.1
      change (∫⁻ u,ENNReal.ofReal (Z u) ∂vlasovMeasure (D.F N) s)≤_
      rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>norm_nonneg _))]
      have hR := h.2.2.1
      change (∫ u,Z u ∂vlasovMeasure (D.F N) s) ≤ C₁ *
        (↑(shellJ (a.B N) (a.c N)+1) : ℝ)* (a.L N)^2*a.B N^a.d at hR
      exact ENNReal.ofReal_le_ofReal (by simpa only [J₁,J,Nat.cast_add,Nat.cast_one] using hR))
    (by
      intro i
      let Z (u : Phase) := ‖fderiv ℝ (fun v : Pos=>A i (u.1,v)) u.2‖
      have h := hrow₂ i
      have hI : Integrable Z (vlasovMeasure (D.F N) s) := h.2.1
      change (∫⁻ u,ENNReal.ofReal (Z u) ∂vlasovMeasure (D.F N) s)≤_
      rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>norm_nonneg _))]
      have hR := h.2.2.2
      change (∫ u,Z u ∂vlasovMeasure (D.F N) s) ≤ C₂ *
        (↑(shellJ (a.B N) (a.c N)+1) : ℝ)* (a.L N)^2*a.B N^a.d at hR
      exact ENNReal.ofReal_le_ofReal (by simpa only [J₂,J,Nat.cast_add,Nat.cast_one] using hR))
  have hA : midAClamped D.α D.T D.χ (a.c N) (a.B N) (a.nu N) (a.L N) (D.F N) D.flow.Φ s=A :=
    cut_mix_A_eq D hm hn hc hcB hν hL.le hL1 hs
  have he : V = fun X=>(N:ℝ)⁻¹ * midTripleSum (fun i j k=>
      midShiftedResidualDensity D.α D.g s p A F U R X i j k -
        midShiftedResidualDensity D.α (D.F N) s p A F U R X i j k) := by
    funext X
    unfold V cut_mix_nine_defect cut_sub_mix_raw_residual midPhysicalE2Density
    rw [hA,←mul_sub]
    congr 1
    unfold midTripleSum
    simp_rw [←Finset.sum_sub_distrib]
    congr! 3
    split_ifs <;> first | rfl | simp
  rw [he]
  refine ⟨H.1,H.2.trans ?_⟩
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn
  have hn0 : 0<(N:ℝ) := by linarith
  have hJN : J≤(Cj+1)*(N:ℝ) := by
    have h := hj z hz
    rw [Real.rpow_one] at h
    unfold J
    nlinarith
  have hB1 : a.B N≤1 := hBL.trans hL1
  have hBd : a.B N^a.d≤1 := Real.rpow_le_one hB.le hB1 hd
  have hJL : (N:ℝ)⁻¹*(J₁+J₂)≤(Cj+1)*(C₁+C₂) := by
    unfold J₁ J₂
    calc
      _ = ((C₁+C₂)*(J/(N:ℝ)))*((a.L N)^2*a.B N^a.d) := by ring
      _ ≤ ((C₁+C₂)*(Cj+1))*1 := by
        gcongr
        · exact (div_le_iff₀ hn0).mpr hJN
        · exact (mul_le_mul (pow_le_one₀ hL.le hL1) hBd (by positivity) zero_le_one).trans_eq (one_mul 1)
      _ = _ := by ring
  have hD : 0 ≤ midD a N := by unfold midD; positivity
  calc
    _ ≤ E*(B*((Cj+1)*(C₁+C₂))+2*B+2*B) := by gcongr
    _ = E*Cp*((Cj+1)*(C₁+C₂)+4)*(N:ℝ)^η*midD a N := by unfold B; ring
    _ ≤ _ := by gcongr; exact (le_div_iff₀ hh).mpr (mul_le_of_le_one_right hD hh1)

end RieszChaos.ProofsB
