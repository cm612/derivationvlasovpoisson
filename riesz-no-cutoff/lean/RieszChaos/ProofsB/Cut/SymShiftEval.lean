module
public import RieszChaos.ProofsB.Cut.SymMidTrial
public import RieszChaos.ProofsB.Mid.MidE2N5Eval
public import RieszChaos.ProofsB.Mid.MidE2SmallEval
public import RieszChaos.ProofsB.Mid.MidE2DAEval
public import RieszChaos.ProofsB.Mid.MidE2MutualEval
public import RieszChaos.ProofsB.Mid.MidE2MarkedEval

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology Interval InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_drift_eval {N : ℕ} (Lw : CutTrial) (ρ : ℕ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := micTriDrift Lw.T (sc.h N) (cut_sym_Q Lw ρ N (sc.r N)) Lw.flow.Φ s
    let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
    cut_sym_part Lw ρ sc s 0 X=(N:ℝ)⁻¹*midTripleSum (fun i j k=>
      p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)) := rfl
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_spatial_eval {N : ℕ} (Lw : CutTrial) (ρ : ℕ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
    let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
    cut_sym_part Lw ρ sc s 1 X= -(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 (A (X i) (X k)))) := by
  intro p A
  let V (i j k : Fin N) := fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 (A (X i) (X k))
  unfold cut_sym_part midShiftedDensityParts
  have he (i j k : Fin N) : -(fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 ((N:ℝ)⁻¹•A (X i) (X k)))=(-(N:ℝ)⁻¹)*V i j k := by
    unfold V
    rw [map_smul,smul_eq_mul,neg_mul]
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>-(fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 ((N:ℝ)⁻¹•A (X i) (X k))))=_
  simp_rw [he]
  rw [mid_triple_sum_scale]
  change (N:ℝ)⁻¹*(-(N:ℝ)⁻¹*midTripleSum V)=-(((N:ℝ)^2)⁻¹*midTripleSum V)
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_small_eval {N : ℕ} (Lw : CutTrial) (ρ : ℕ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
    let U₁ (i k : Phase) := Lw.χ (‖i.1-k.1‖/sc.c N)•rieszKernel 2 (i.1-k.1)
    let U₂ (i k : Phase) := Lw.χ (‖i.2-k.2‖/sc.nu N)•midAnnulusSpace 2 Lw.χ (sc.c N) (sc.B N) (i.1-k.1)
    let V (U : Phase→Phase→Pos) (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    cut_sym_part Lw ρ sc s 9 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V U₁ (X i) (X j) (X k)) ∧
    cut_sym_part Lw ρ sc s 10 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V U₂ (X i) (X j) (X k)) := by
  intro p g A U₁ U₂ V
  constructor
  · unfold cut_sym_part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*V U₁ (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring
  · unfold cut_sym_part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*V U₂ (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_U_eval {N : ℕ} (Lw : CutTrial) (ρ : ℕ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
    let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
    let U (i k : Phase) := (sc.L N)⁻¹•n2LU 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ i k
    cut_sym_part Lw ρ sc s 2 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (U (X i) (X k))) := by
  intro p A U
  unfold cut_sym_part midShiftedDensityParts
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*
    fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (U (X i) (X k)))=_
  rw [mid_triple_sum_scale]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_DA_eval {N : ℕ} (Lw : CutTrial) (ρ : ℕ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
    let D1 (i k : Phase) := fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2
    let D2 (i k : Phase) := fderiv ℝ (fun v : Pos=>A i (k.1,v)) k.2
    let Δ (i : Fin N) := rieszAcceleration 2 X i-rieszField 2 Lw.g s (position (X i))
    cut_sym_part Lw ρ sc s 3 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j) (D1 (X i) (X k) (Δ i)+D2 (X i) (X k) (Δ k))) := by
  intro p g A D1 D2 Δ
  unfold cut_sym_part midShiftedDensityParts
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)
    (D1 (X i) (X k) (Δ i)+D2 (X i) (X k) (Δ k)))=_
  rw [mid_triple_sum_scale]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_mutual_eval {N : ℕ} (Lw : CutTrial) (ρ : ℕ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
    let U (i k : Phase) := regularisedKernel 2 Lw.χ (sc.B N) (position i-position k)
    let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    cut_sym_part Lw ρ sc s 8 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (X i) (X j) (X k)) := by
  intro p g A U V
  unfold cut_sym_part midShiftedDensityParts
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*V (X i) (X j) (X k))=_
  rw [mid_triple_sum_scale]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_sym_E2_marked_eval {N : ℕ} (Lw : CutTrial) (ρ : ℕ → ℝ) (sc : MidScales) (s : ℝ) (sourceJ : Bool) (X : Config N) :
    let p := cut_sym_p Lw ρ N (sc.r N) (sc.h N) s
    let g := midMarkedGradient p sourceJ
    let A := n2A 2 Lw.g Lw.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Lw.flow.Φ
    let U := midMarkedForce 2 Lw.χ Lw.g sc N s sourceJ
    cut_sym_part Lw ρ sc s (if sourceJ then 7 else 6) X=
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g U true (X i) (X j) (X k)) := by
  intro p g A U
  cases sourceJ
  · unfold cut_sym_part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*midShiftedEval N A g U true (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring
  · unfold cut_sym_part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*midShiftedEval N A g U true (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring

end RieszChaos.ProofsB
