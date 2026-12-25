module
public import ChaosF.Section6.Proofs.CurrentReceiverGeometryReceivers
public import ChaosF.Section6.Proofs.CurrentColourCost
public import ChaosF.Section6.Proofs.CurrentGeometryScales
public import ChaosF.Section6.Proofs.CurrentGeometryMesh
public import ChaosF.Section6.Proofs.CurrentCoarseAdj
public import ChaosF.Section6.Proofs.CurrentImpulseKernel

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- Uniform normalized geometry for every receiver-colour selector,
before any source mark is conditioned upon. The confidence parameter
is explicit so the final OffGood assembly can spend it once. -/
theorem current_scaled_geometry_event {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hInner : L.InnerL)
    (hpad : L.I.h≤pad/2) (μ : Measure Phase) [IsProbabilityMeasure μ] (K A Cw : ℝ)
    (hK : 0≤K) (hA : 0≤A) (hCw : 0≤Cw)
    (hμ : μ≤ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (n m : ℕ) (hn : 1≤n) (hnp : (n:ℝ)≤A*likelihoodScale N)
    (hr : 0<rCur L) (hr₁ : rCur L≤1)
    (hmesh : (2*(Cw*logScale N^2)+1)*(N:ℝ)^(-10:ℝ)≤rCur L) :
    let r := 7*scRf N
    let Bq := charge N/scRf N^2
    let W := (2*Real.exp 1*16*K*coarseMassK Cf cf*(343+49*(1+Cf))*(1+64*K*coarseMassK Cf cf)
      +4*A*(2*m))*(logScale N)^2*((N:ℝ)*L.I.h)
    let B := (4*A+1)*(2*m)*likelihoodScale N*Bq
    ∃ G : Set (Config N), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤(N:ℝ≥0∞)^26*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,∀ adj hit : Phase→Phase→Prop,∀ fast : Phase→Prop,
        (∀ z w,adj z w→adj w z) →
        (∀ z w,hit z w→currentEncounter F L r (logScale N^2) Cf z w) →
        (∀ i,fast (Z i)→∀ t∈Icc L.I.a L.I.b,∀ u∈Icc L.I.a L.I.b,
          ‖currentMarkPath F L (Z i) t-currentMarkPath F L (Z i) u‖≤Cw*logScale N^2*|t-u|) →
        ∀ c : Fin N→Bool,
          let E := currentRedEdges Z (currentRed c) adj hit fast m
          (E.card:ℝ)*Bq≤W ∧
          (∀ u∈Icc L.I.a L.I.b,∀ y≥rCur L,∀ X : Pos,
            ((E.filter (fun e=>‖currentMarkPath F L (Z e.1) u-X‖≤y)).card:ℝ)*Bq≤W*y^3+B) := by
  intro r Bq W B
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by have := hF.two; omega)
  have hh : 0<L.I.h := by rw [hInner.1]; exact Real.rpow_pos_of_pos hNpos _
  have hh1 : L.I.h≤1 := by rw [hInner.1]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hR : 0<scRf N := Real.rpow_pos_of_pos hNpos _
  have hL1 := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hU : 0<logScale N^2 := pow_pos (zero_lt_one.trans_le hL1) _
  have hBq : 0≤Bq := by unfold Bq charge; positivity
  obtain ⟨S,Y,hS,hY,hcover,hcoverY,hgrid⟩ := current_geometry_mesh N hF.two L.I.a L.I.b (rCur L) (Cw*logScale N^2)
    hL.order (hL.len.trans hh1) hr hr₁ (by positivity) hmesh
  obtain ⟨G,hG,hPr,hGeom⟩ := current_receiver_geometry_on_receivers L r (logScale N^2) P Bs T pad Cf cf Λ hF hL hh hpad
    (by unfold r; positivity) hU μ K hK hμ S Y ((N:ℝ)^(-10:ℝ)) (Cw*logScale N^2) (rCur L)
    (by positivity) (by positivity) hr hS hY hcover hcoverY (2*m) n hn
  have hscale := current_geometry_scales N hF.two K Cf (coarseMassK Cf cf) A hK hF.env.data.C_pos.le
    (coarseMassK_nonneg Cf cf hF.env.data.C_pos.le) hA (2*m) n hnp
  have hscale' := hscale
  rw [←hInner.1] at hscale'
  push_cast at hscale'
  refine ⟨G,hG,?_,?_⟩
  · refine hPr.trans ?_
    have hreal := ENNReal.ofReal_le_ofReal hgrid
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast] at hreal
    exact mul_le_mul' hreal le_rfl
  intro Z hZ adj hit fast hsym hhit hfast c
  let E := currentRedEdges Z (currentRed c) adj hit fast m
  let X := fun i t=>(F.E.φ t L.I.a (Z i)).1
  have hpath (i : Fin N) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : currentMarkPath F L (Z i) t=X i t := by
    unfold currentMarkPath X
    rw [RepulsiveChaos.tpClamp_of_mem ⟨hF.ok.start.trans (hL.start.trans ht.1),ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩]
  have hinc (i : Fin N) : (E.filter (fun a=>i∈coefPairSupport a)).card≤2*m := by
    have H := current_red_edges_incidence Z (currentRed c) adj hit fast m hsym i
    have he : E.filter (fun a=>i∈coefPairSupport a)=
        (currentRedEdges Z (currentRed c) adj hit fast m).filter (fun a=>i∈({a.1,a.2}:Finset (Fin N))) := by
      ext a; simp [E,coefPairSupport]
    rw [he]
    exact H
  have hgood (a : Fin N×Fin N) (ha : a∈E) : a.1≠a.2 ∧ currentEncounter F L r (logScale N^2) Cf (Z a.1) (Z a.2) := by
    obtain ⟨_,hne,_,hhit',_,_,_,_⟩ := Finset.mem_filter.mp ha
    exact ⟨hne,hhit _ _ hhit'⟩
  have hmod (a : Fin N×Fin N) (ha : a∈E) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) (u : ℝ) (hu : u∈Icc L.I.a L.I.b) :
      ‖X a.1 t-X a.1 u‖≤Cw*logScale N^2*|t-u| := by
    rw [←hpath _ _ ht,←hpath _ _ hu]
    exact hfast a.1 (Finset.mem_filter.mp ha).2.2.2.2.1 t ht u hu
  obtain ⟨hcard,hball⟩ := hGeom Z hZ E hmod hinc hgood
  refine ⟨(mul_le_mul_of_nonneg_right hcard hBq).trans (by simpa only [r,Bq,W,Nat.cast_mul,Nat.cast_ofNat] using hscale'.1),?_⟩
  intro u hu y hy x
  have heq : E.filter (fun e=>‖currentMarkPath F L (Z e.1) u-x‖≤y)=E.filter (fun e=>‖X e.1 u-x‖≤y) := by
    ext e
    simp only [Finset.mem_filter,hpath _ _ hu]
  rw [heq]
  have H := mul_le_mul_of_nonneg_right (hball u hu y hy x) hBq
  refine H.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hscale'.1 (pow_nonneg (hr.le.trans hy) 3)
  have h2 := hscale'.2
  unfold W B r Bq at *
  push_cast at H ⊢
  nlinarith only [h1,h2]

end ChaosF.Proofs
