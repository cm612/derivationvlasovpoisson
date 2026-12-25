module
public import ChaosF.Section5.Proofs.CentralDefectColour

@[expose] public section
namespace ChaosF.Proofs
open Finset MeasureTheory Set Classical RepulsiveChaos
open scoped ENNReal

/-- Uniform list and colour test from the exact conditional bound.
The bad-colour fraction is N^-100, not a union over 2^N colours. -/
theorem central_defect_lists {N : ℕ} (hN : 2≤N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ) (U C J G Dmax D₂ ell L M : ℝ)
    (hC : 0≤C) (hU : 0≤U) (hG : 0≤G) (hell : 0≤ell) (hL : 0≤L) (hM : 0≤M)
    (hd : ∀ x y,0≤d x y) (hdm : Measurable (Function.uncurry d))
    (hWm : Measurable (Function.uncurry W)) (hW : ∀ x y,0≤W x y ∧ W x y≤C)
    (hWs : ∀ x y,W x y=W y x) (hVm : Measurable (Function.uncurry (visitGram μ N W)))
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (hKc : ∀ x z,∫ y,K x y z ∂μ=0) (hcrude : ∀ x y z,|K x y z|≤M)
    (hcap : ell*(U*Dmax*J)≤1) (lists : Finset (Finset (Fin N))) :
    ∃ H : Set (Config N),MeasurableSet H ∧
      (Measure.pi (fun _ : Fin N=>μ)) Hᶜ ≤ ENNReal.ofReal ((lists.card:ℝ)*(N:ℝ)^100*
        (2*Real.exp (2*ell^2*(U^2*G*D₂)-ell*L))) ∧
      ∀ w∈H,∀ S∈lists,CentralDefectGeometry μ W d S J G Dmax D₂ w→
        |centralDistinctTotal K S w|≤8*(L+(N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M)) := by
  let B := fun (c : Fin N→Bool) (S : Finset (Fin N))=>{w | CentralDefectGeometry μ W d S J G Dmax D₂ w ∧ L≤|centralColourTotal K S c w|}
  let δ := 2*Real.exp (2*ell^2*(U^2*G*D₂)-ell*L)
  have hBm (c : Fin N→Bool) (S : Finset (Fin N)) : MeasurableSet (B c S) :=
    (central_defect_geom_meas μ W d hWm hdm hVm S J G Dmax D₂).inter
      (measurableSet_le measurable_const (central_colour_total_meas K hKm S c).abs)
  have hprob (c : Fin N→Bool) (S : Finset (Fin N)) : (Measure.pi (fun _ : Fin N=>μ)) (B c S)≤ENNReal.ofReal δ := by
    unfold δ
    rw [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    exact central_defect_fibre (by omega) μ K d W U C J G Dmax D₂ ell L hC hU hG hell hd hdm hWm hW hWs hVm hKm hK hKc hcap S c
  obtain ⟨H,hHm,hHp,hH⟩ := colour_lists_union (by omega : 1≤N) (Measure.pi (fun _ : Fin N=>μ))
    B hBm lists δ (by unfold δ; positivity) (fun c S _=>hprob c S)
  refine ⟨H,hHm,hHp,?_⟩
  intro w hw S hS hgeom
  let good := fun c : Fin N→Bool=>w∉B c S
  have hgood (c : Fin N→Bool) (hc : good c) : |centralColourTotal K S c w|≤L := by
    by_contra hn
    exact hc ⟨hgeom,(lt_of_not_ge hn).le⟩
  have hbad : ((univ.filter (fun c=>¬good c)).card:ℝ)≤(N:ℝ)^(-100:ℤ)*2^N := by
    have he : (univ.filter (fun c=>¬good c))=univ.filter (fun c=>w∈B c S) := by ext c; simp [good]
    rw [he]
    convert (hH w hw S hS).le using 2
    congr 1
    ext c; simp
  apply central_distinct_from_colours hN K S w good L ((N:ℝ)^3*M) ((N:ℝ)^(-100:ℤ)) hL
    (by positivity) (by positivity) hgood (fun c=>central_colour_crude K S c w M hM hcrude)
  convert hbad using 2
  congr 1
  ext c; simp

end ChaosF.Proofs
