module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CoefCappedRows
public import ChaosF.Section5.Proofs.CoefNearMoments
public import ChaosF.Section5.Proofs.CoefClassScales
public import ChaosF.Section5.Proofs.CoefNearArith

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 790000 in
/-- The capped small-impulse absolute rows and their square sum on
a single good set, with all source labels kept. -/
theorem coef_near_event (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CM : ℝ) (hp : 0 < pad) (hCf : 0 < Cf) (ha : 0 < a) :
    ∃ C : ℝ,0 < C ∧ ∃ k N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N ≥ N₀,2 ≤ N → ∀ t∈Icc 0 T,
      let W := coefNearKernel χ E N Cf CM t
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧ ∀ w∈G,
        ∃ D : Finset (Fin N),(D.card:ℝ) ≤ C*logScale N^k*likelihoodScale N ∧
          (∀ i∉D,∑ j∈univ.erase i,W (w i) (w j) ≤ C*logScale N^k*(tStar N+coefExteriorCap Cf CM N)) ∧
          ∑ i∈Dᶜ,(∑ j∈univ.erase i,W (w i) (w j))^2 ≤ C*logScale N^k*scH N := by
  let c := max 1 CM
  let B := c*(16+2*Cf)
  let A := c*(3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 ≤ A := mul_nonneg hc.le (mul_nonneg (by unfold RepulsiveChaos.ballVol; positivity) (RepulsiveChaos.rhoBound_nonneg hCf.le))
  obtain ⟨C₀,hC₀,Nm,hM⟩ := coef_abs_moment T pad Cf cf hp hCf
  let D := c^2*C₀
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨Na,hNa⟩ := coef_class_row_absorb A hA
  obtain ⟨Cr,hCr,k,Nr,hR⟩ := coef_capped_rows a ha
  let C := 2*Cr+2*Real.exp 1*(D+A^2)+2*(a+4)*3*(3*(2*Cr)^2)*2*(1+B^2)
  let l := max (2*k) 3
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,l,max Nm (max Na Nr),?_⟩
  intro E hE hET N hN h2 t ht W
  let h := scH N
  let d := scd N
  let p := likelihoodScale N
  let L := logScale N
  let q := charge N
  let s := tStar N+coefExteriorCap Cf CM N
  obtain ⟨hh,_,hd,hq,hp',_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  obtain ⟨hts,_,_⟩ := coef_large_scales N h2
  obtain ⟨hnhd,hhd,hb0,heb0⟩ := coef_class_scales N h2
  have hL : 1 ≤ L := mid_logScale_one_le N h2
  have hs : 0 < s := by unfold s coefExteriorCap; positivity
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn0 _
  have hnq : (N:ℝ)*q=1 := by unfold q charge; field_simp
  have hnq2 : (N:ℝ)^2*q^2=1 := by rw [←mul_pow,hnq,one_pow]
  have hqcap := coef_tStar_cap N h2
  obtain ⟨hpad,hm,hsym,hmom⟩ := hM E hE hET N (by omega) h2 t ht
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hcW : t-h∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2,hh]⟩
  let μ := RepulsiveChaos.markLaw E.f t
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let m₁ := A*q*h*d
  let m₂ := D*L^3*q^2*h
  have hm₁0 : 0 ≤ m₁ := by unfold m₁; positivity
  have hm₂0 : 0 ≤ m₂ := by unfold m₂; positivity
  obtain ⟨hWm,hWb,hWs,hmean,hsecond⟩ := coef_near_kernel_moments (CM:=CM) hχ hE hε h2 htW hcW hC₀ hm hmom
  have hms : (N:ℝ)*m₁ ≤ s := by
    have he := hNa N (by omega) h2
    have he' : A*h*d ≤ tStar N := by
      apply (div_le_one hts).1
      simpa only [mul_div_assoc,mul_assoc] using he
    calc
      _ = A*((N:ℝ)*q)*h*d := by unfold m₁; ring
      _ = A*h*d := by rw [hnq,mul_one]
      _ ≤ tStar N := he'
      _ ≤ s := le_add_of_nonneg_right (by unfold coefExteriorCap; positivity)
  obtain ⟨G,hG,hGo⟩ := hR N (by omega) h2 μ W s m₁ m₂ hs hm₁0 hm₂0 hWm hWb hWs hmean hsecond hms
  obtain ⟨hrow,hsqBound⟩ := coef_near_arith N k h2 D A B Cr a hD hA hB hCr ha
  refine ⟨G,hG,?_⟩
  intro w hw
  obtain ⟨D₁,hD₁,hr,hsq⟩ := hGo w hw
  refine ⟨D₁,hD₁.trans (mul_le_mul_of_nonneg_right hrow hp'.le),fun i hi=>(hr i hi).trans (mul_le_mul_of_nonneg_right hrow hs.le),?_⟩
  exact hsq.trans hsqBound

end ChaosF.Proofs
