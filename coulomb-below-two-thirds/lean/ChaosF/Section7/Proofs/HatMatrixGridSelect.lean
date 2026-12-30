module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixProbeBoundsMono
public import ChaosF.Section7.Proofs.MatrixGridSelect

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
theorem hat_matrix_grid_select_event (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0<κ) (ha : 0<a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N)  ,N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→scTau N≤pad/2→
      ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ curJointLaw F N L.I.a Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
        ∀ p∈G,(∀ i,‖p.2 i‖≤1)→∀ (S₀ : Finset (Fin N)) (Λ₀ : ℝ),0≤Λ₀→L.I.Prices F.E false Λ₀ S₀ (shift p.1 p.2)→
        (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d ((shift p.1 p.2) i) ((shift p.1 p.2) l))≤Λ₀)→
        ∃ O : Finset (Fin N),(O.card:ℝ)≤4*(a+31)*matrixDelK*(1+(⌈Λ₀⌉₊:ℝ))^2*logScale N^2*likelihoodScale N ∧
          ∀ S⊆S₀\O,∀ Λ₁ : ℝ,0≤Λ₁→
            (∀ z∈Icc (F.E.ε N) (scRho N),∀ i∈S,(((S.erase i).filter (Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)→
            (∀ i∈S,∑ j∈S.erase i,Tw F L false (shift p.1 p.2) (Icc F.α F.θ) i j≤Λ₁)→
            (∀ z∈Icc (F.E.ε N) (scRho N),∀ i∈S,∀ j∈S,Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→
              hatMatrixMask F L ((250000/gz 2 N)*(Cc*logScale N^mc)) i j p.1 ∧ hatMatrixMask F L ((250000/gz 2 N)*(Cc*logScale N^mc)) j i p.1)→
            ∀ z∈Icc (F.E.ε N) (scRho N),HatMatrixProbeBounds F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z
              (matrixGridK N a (C*logScale N^m) Λ₀ Λ₁) S₀ S := by
  obtain ⟨C,hC,m,N₀,hRaw⟩ := hat_matrix_raw_tests P hP Bs T pad Cf cf κ Cc Cl mc ml hκ χ hχ
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L hN hF hOut hpad
  have hL := hOut.1
  let back := false
  let B₀ := (250000/gz 2 N)*(Cc*logScale N^mc)
  obtain ⟨R,hR,hRvalid,hRcover⟩ := matrix_radius_grid N hF.two F.E hF.env.beta
  let A := C*logScale N^m
  let μ := curJointLaw F N L.I.a
  obtain ⟨k,hk,hkmax,G,hG,hG'⟩ := hat_matrix_grid_confidence hF.two a ha R hR μ
    (fun k z p=>HatMatrixRawTests F L χ κ z A B₀ k p)
    (fun k hk z hz=>hRaw F N L hN hF hOut hpad z (hRvalid z hz) k hk)
  refine ⟨G,hG.1,hG.2,?_⟩
  intro p hp hu S₀ Λ₀ hΛ₀ hprice hcap
  let Z := shift p.1 p.2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hlog := prc_logScale_ge_one hF.two
  have hp₀ : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hA : 0≤A := by unfold A; positivity
  let B := (1+(⌈Λ₀⌉₊:ℝ))^2*matrixDelK*k
  have hB₀ : 0≤B := by unfold B matrixDelK; positivity
  let Q := fun z O=>∀ S⊆S₀\O,∀ Λ₁ : ℝ,0≤Λ₁→
    (∀ i∈S,(((S.erase i).filter (Fine F L back Z (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ₁)→
    (∀ i∈S,∑ j∈S.erase i,Tw F L back Z (Icc F.α F.θ) i j≤Λ₁)→
    (∀ i∈S,∀ j∈S,Fine F L back Z (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→
      hatMatrixMask F L B₀ i j p.1 ∧ hatMatrixMask F L B₀ j i p.1)→
    HatMatrixProbeBounds F L back Z (hatMatrixY F L χ p) κ z (matrixSelectK N k A Λ₀ Λ₁) S₀ S
  obtain ⟨O,hO,hQ⟩ := matrix_grid_deletion R B Q
    (fun z hz=>hat_matrix_raw_select F L χ p P Bs T pad Cf cf _ κ z A Λ₀ B₀ k hF hL hpad
      (hRvalid z hz) hA hΛ₀ S₀ hprice hcap hu (hG' p hp z hz))
  refine ⟨O,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hR hB₀
    have hk' := mul_le_mul_of_nonneg_left hkmax
      (show 0≤4*logScale N*((1+(⌈Λ₀⌉₊:ℝ))^2*matrixDelK) by unfold matrixDelK; positivity)
    unfold B at h
    nlinarith only [hO,h,hk']
  intro S hS Λ₁ hΛ₁ hFine hTr hmask z hz
  obtain ⟨y,hy,hzy,hyz⟩ := hRcover z hz
  obtain ⟨D,hDO,hD⟩ := hQ y hy
  have hSD : S⊆S₀\D := fun i hi=>Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp (hS hi)).1,fun h=>(Finset.mem_sdiff.mp (hS hi)).2 (hDO h)⟩
  have H := hD S hSD Λ₁ hΛ₁ (hFine y (hRvalid y hy)) hTr (hmask y (hRvalid y hy))
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hh := ht.trans_le hth
  let μ₀ := RepulsiveChaos.markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hF.env.data.toDensData L.I.a
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨_,hT,_⟩ := matrix_theta_facts (L.I.from' back) P Bs T pad Cf cf hF hpad (μ:=μ₀) rfl
  obtain ⟨_,hBK,_,_⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf _ hF hL hpad (μ:=μ₀) rfl
  have hz₀ : 0<z := (Real.rpow_pos_of_pos hn _).trans_le hz.1
  have H' := hat_matrix_probe_bounds_radius F L back Z (hatMatrixY F L χ p) κ z y _ hκ.le hz₀ hzy hyz S₀ S
    (fun i j=>hT _ _) (fun i j=>(hBK _ _).1) (matrix_bn_nonneg F L back Z S₀ hprice hh hL.order) H
  apply hat_matrix_probe_bounds_mono F L back Z (hatMatrixY F L χ p) κ z _ _ ?_ hF.two hh S₀ S H'
  unfold matrixSelectK matrixGridK
  have hk' : (k:ℝ)/likelihoodScale N≤(a+31)*logScale N :=
    (div_le_iff₀ hp₀).mpr (hkmax.trans_eq (by ring))
  have H := mul_le_mul_of_nonneg_left hk' (show 0≤100*Λ₁^2*Λ₀^2*logScale N by positivity)
  change 4*((1+2*Real.exp 1)*A+100*(k:ℝ)*Λ₁^2*Λ₀^2*logScale N/likelihoodScale N)≤
    4*((1+2*Real.exp 1)*A+100*(a+31)*Λ₁^2*Λ₀^2*logScale N^2)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  calc
    _=100*Λ₁^2*Λ₀^2*logScale N*((k:ℝ)/likelihoodScale N) := by ring
    _≤_ := H.trans_eq (by ring)

end ChaosF.Proofs
