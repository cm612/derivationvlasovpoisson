module
public import RepulsiveChaos.Final.Proofs.LikelihoodIntegral
public import RepulsiveChaos.Likelihood.Outer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

theorem stopped_integral_inequality (δ σ T pad Cd cd Cext B0 L0 : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (CB γ : ℝ) (hCB : 0 < CB) (hγ : 0 < γ) (hCext : 0 ≤ Cext) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ χ : ℝ → ℝ, RadialCutoff χ → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ τ ∈ Icc 0 T,
      ∀ mesh : Finset ℝ, (∀ t ∈ mesh, t ∈ Icc 0 T) → (∀ t ∈ Icc 0 T, ∃ s ∈ mesh, s ≤ t ∧ t-s ≤ 1/(N:ℝ)^4) →
      (∀ t ∈ Icc 0 τ, IntegrableOn (fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u
          (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
        |∫ u in Icc 0 t, scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u (particleFlow δ σ u Z)| ≤
          CB*likelihoodScale δ N*(N:ℝ)^(-γ)+Cext*(∫ u in Icc 0 t, likelihoodEnvelope δ σ f Z u)) →
      (∀ s ∈ mesh, s ≤ τ → IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)) (Icc 0 s) volume ∧
        |∫ u in Icc 0 s, scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)| ≤ likelihoodScale δ N*(N:ℝ)^(-γ)) →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, |likelihood δ σ f t Z-likelihood δ σ f s Z| ≤ L0*(N:ℝ)^3*|t-s|) →
      (∀ χ' : ℝ → ℝ, RadialCutoff χ' → ∀ t ∈ Icc 0 T, IntegrableOn (fun u => scoreSum f (nearForce χ' δ σ N) u (particleFlow δ σ u Z)) (Icc 0 t) volume →
        IntegrableOn (fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ' δ σ N x) u (particleFlow δ σ u Z)) (Icc 0 t) volume →
        |likelihood δ σ f t Z-((∫ u in Icc 0 t, scoreSum f (nearForce χ' δ σ N) u (particleFlow δ σ u Z))+
          ∫ u in Icc 0 t, scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ' δ σ N x) u (particleFlow δ σ u Z))| ≤ B0*t) →
      ∀ t ∈ Icc 0 τ, |likelihood δ σ f t Z| ≤
        (3+Cext*T)*likelihoodScale δ N+Cext*∫ u in Icc 0 t, max 0 (likelihood δ σ f u Z) := by
  have hα : 0 < (1/6-δ/8:ℝ) := by linarith
  have hpLim : Tendsto (likelihoodScale δ) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hγLim : Tendsto (fun N : ℕ => (N:ℝ)^(-γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp
    (hpLim.eventually_ge_atTop (max 0 B0 * max 0 T))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp
    (hγLim.eventually_lt_const (show 0 < 1/(CB+1) by positivity))
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 0 L0))
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro f hf N hN hN2 χ hχ Z hZ τ hτ mesh hmesh hmeshClose hext hnear hlip hFTC t ht
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNreal : 1 ≤ (N:ℝ) := by exact_mod_cast hN1
  let p := likelihoodScale δ N
  have hp1 : 1 ≤ p := Real.one_le_rpow hNreal hα.le
  have hp0 : 0 ≤ p := by linarith
  have hpBig : max 0 B0 * max 0 T ≤ p := hN₁ N (by omega)
  have hLBig : max 0 L0 ≤ (N:ℝ) := hN₃ N (by omega)
  have hgam : (CB+1)*(N:ℝ)^(-γ) ≤ 1 := by
    have hh := hN₂ N (by omega : N₂ ≤ N)
    have hh' : (N:ℝ)^(-γ)*(CB+1) < 1 := (lt_div_iff₀ (by positivity : 0 < CB+1)).mp hh
    linarith only [hh']
  have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hτ.2⟩
  obtain ⟨s,hs,hsle,hclose⟩ := hmeshClose t htT
  have hsT := hmesh s hs
  have hsτ : s ∈ Icc 0 τ := ⟨hsT.1,hsle.trans ht.2⟩
  have hsnon : 0 ≤ s := hsT.1
  have hsTle : s ≤ T := hsT.2
  let L := fun u => likelihood δ σ f u Z
  let g := fun u => max 0 (L u)
  let I := ∫ u in Icc 0 s, scoreSum f (nearForce χ δ σ N) u (particleFlow δ σ u Z)
  let E := ∫ u in Icc 0 s, scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u
    (particleFlow δ σ u Z)
  have hinterp : |L t-L s| ≤ p := by
    have hh := hlip t htT s hsT
    change |L t-L s| ≤ L0*(N:ℝ)^3*|t-s| at hh
    rw [abs_of_nonneg (sub_nonneg.mpr hsle)] at hh
    have hL : L0 ≤ max 0 L0 := le_max_right _ _
    have hL0 : 0 ≤ max 0 L0 := le_max_left _ _
    have hd0 : 0 ≤ t-s := sub_nonneg.mpr hsle
    calc
      _ ≤ L0*(N:ℝ)^3*(t-s) := hh
      _ ≤ max 0 L0*(N:ℝ)^3*(t-s) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hL (by positivity)) hd0
      _ ≤ max 0 L0*(N:ℝ)^3*(1/(N:ℝ)^4) := mul_le_mul_of_nonneg_left hclose (by positivity)
      _ = max 0 L0/(N:ℝ) := by field_simp
      _ ≤ 1 := (div_le_iff₀ hNpos).mpr (by simpa using hLBig)
      _ ≤ p := hp1
  have hbias : |L s-(I+E)| ≤ p := by
    have hh := hFTC χ hχ s hsT (hnear s hs hsτ.2).1 (hext s hsτ).1
    change |L s-(I+E)| ≤ B0*s at hh
    exact hh.trans ((mul_le_mul (le_max_right 0 B0) (hsT.2.trans (le_max_right 0 T))
      hsT.1 (le_max_left 0 B0)).trans hpBig)
  have hNear : |I| ≤ p*(N:ℝ)^(-γ) := (hnear s hs hsτ.2).2
  have hExt : |E| ≤ CB*p*(N:ℝ)^(-γ)+Cext*(∫ u in Icc 0 s, likelihoodEnvelope δ σ f Z u) :=
    (hext s hsτ).2
  have hsmall : p*(N:ℝ)^(-γ)+CB*p*(N:ℝ)^(-γ) ≤ p := by
    have h := mul_le_mul_of_nonneg_right hgam hp0
    nlinarith only [h]
  have hgcont : ContinuousOn g (Icc 0 T) := by
    have hc := (stop_likelihood_regular (δ:=δ) hf hN1 hσ (by linarith)).2.1 Z
    exact continuous_max.comp_continuousOn (continuousOn_const.prodMk hc)
  have hgint : IntegrableOn g (Icc 0 t) volume :=
    hgcont.integrableOn_Icc.mono_set (Icc_subset_Icc_right htT.2)
  have hgs : IntegrableOn g (Icc 0 s) volume := hgint.mono_set (Icc_subset_Icc_right hsle)
  have hgmono : (∫ u in Icc 0 s,g u) ≤ ∫ u in Icc 0 t,g u :=
    setIntegral_mono_set hgint (Eventually.of_forall (fun u => le_max_left _ _))
      (Eventually.of_forall (Icc_subset_Icc_right hsle))
  have henv : (∫ u in Icc 0 s,likelihoodEnvelope δ σ f Z u) =
      s*p+∫ u in Icc 0 s,g u := by
    change (∫ u in Icc 0 s,p+g u) = _
    rw [integral_add (integrableOn_const (by simp [Real.volume_Icc])) hgs]
    simp [integral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal hsT.1]
    <;> ring
  have henvle : Cext*(∫ u in Icc 0 s,likelihoodEnvelope δ σ f Z u) ≤
      Cext*(T*p+∫ u in Icc 0 t,g u) := by
    rw [henv]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hsT.2 hp0) hgmono) hCext
  have htri1 := abs_add_le (L t-L s) (L s)
  rw [sub_add_cancel] at htri1
  have htri2 := abs_add_le (L s-(I+E)) (I+E)
  rw [sub_add_cancel] at htri2
  have htri3 := abs_add_le I E
  change |L t| ≤ (3+Cext*T)*p+Cext*∫ u in Icc 0 t,g u
  linarith only [htri1,htri2,htri3,hinterp,hbias,hNear,hExt,hsmall,henvle]

end RepulsiveChaos.FinalProofs
