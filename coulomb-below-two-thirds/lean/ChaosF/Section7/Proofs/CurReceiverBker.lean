module
public import ChaosF.Section7.Proofs.CurReceiverAverage
public import ChaosF.Section7.Proofs.CurReceiverRows
public import ChaosF.Section7.Proofs.CurReceiverCubeMass
public import ChaosF.Section7.Proofs.CurReceiverScales
public import ChaosF.Section7.Proofs.CurCapScale

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
theorem cur_receiver_bker_event (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ F : Pred,∀ N≥N₀,∀ L : Restart N,∀ Λ,
      F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL →
      ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a) G ∧
        ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          (∀ i∉O,∑ k∈Finset.univ.erase i,L.I.Bker F.E false (rCur L) (Z i) (Z k)≤C*logScale N^m*(charge N/rCur L^3)) ∧
          ∀ k,∑ i∈(Finset.univ\O).erase k,L.I.Bker F.E false (rCur L) (Z i) (Z k)≤C*logScale N^m*(charge N/rCur L^3) := by
  obtain ⟨C,hC,m,No,ho⟩ := cur_receiver_rows (α:=Phase) a ha
  obtain ⟨D,hD,Nl,hl⟩ := coarse_laws P hP Bs T pad Cf cf
  let M := |Cf| * (∫ v : Pos,Real.exp (-(cf*‖v‖)))*(4*Real.pi/3+16*Real.pi)+1
  have hInt : 0≤∫ v : Pos,Real.exp (-(cf*‖v‖)) := integral_nonneg fun _=>(Real.exp_pos _).le
  have hM : 0<M := by unfold M; positivity
  obtain ⟨Nm,hm⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small ((1+D)*M) (47915*eta) 1 0 (by norm_num [eta]) one_pos)
  refine ⟨C,hC,m,No+Nl+Nm,?_⟩
  intro F N hN L Λ hF hL hI
  have hN2 := hF.two
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hr,hd⟩ := cur_scales_exact hN2 L hI
  obtain ⟨hr₀,hrR,hR1,_,_,_,_,hrmass⟩ := cur_receiver_scales hN2
  let r := rCur L
  have hrpos : 0<r := by unfold r; rw [hr]; exact hr₀
  have hr1 : r≤1 := by unfold r; rw [hr]; exact hrR.trans hR1
  have hh : 0<L.I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  let μ := F.hatLaw N L.I.a
  obtain ⟨hprob,_,_,hμ⟩ := hl F N L.I.a (by omega) hF μ (Or.inl rfl)
  letI := hprob
  let K := curCubeNorm r
  have hKm : Measurable K := measurable_const.div ((measurable_const.max measurable_norm).pow_const _)
  have hKb (x : Pos) : 0≤K x ∧ K x≤1 := by
    have hp : 0<max r ‖x‖ := hrpos.trans_le (le_max_left _ _)
    exact ⟨by unfold K curCubeNorm; positivity,(div_le_one (pow_pos hp 3)).mpr (pow_le_pow_left₀ hrpos.le (le_max_left _ _) _)⟩
  have hKs (x : Pos) : K (-x)=K x := by unfold K curCubeNorm; rw [norm_neg]
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  let U := fun z z' : Phase=>(1/L.I.h)*∫ t in Icc L.I.a L.I.b,K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
  obtain ⟨hUm,hUs,hUb,hUr⟩ := cur_receiver_average L P Bs T pad Cf cf Λ hF hL hh μ (1+D)
    (by positivity) hμ K hKm hKb hKs (M*r^(11/4:ℝ)) (by positivity)
    (fun t ht x=>cur_receiver_cube_mass hF.env.data.toRepulsive (hwin t ht) r hrpos hr1 x)
  have hsmall : (1+D)*(M*r^(11/4:ℝ))≤1/(N:ℝ) := by
    have H := hm N (by omega)
    rw [pow_zero,mul_one] at H
    rw [le_div_iff₀ hn]
    have he : (N:ℝ)*r^(11/4:ℝ)=(N:ℝ)^(-47915*eta) := by unfold r; rw [hr]; exact hrmass
    rw [show (1+D)*(M*r^(11/4:ℝ))*(N:ℝ)=((1+D)*M)*((N:ℝ)*r^(11/4:ℝ)) by ring,he]
    simpa only [neg_mul] using H
  obtain ⟨G,hGm,hGp,hG⟩ := ho N (by omega) hN2 μ U hUm hUs hUb (fun z=>(hUr z).trans hsmall)
  refine ⟨G,⟨hGm,by simpa only [one_mul] using hGp⟩,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hrows,hcols⟩ := hG Z hZ
  have he (z z' : Phase) : L.I.Bker F.E false r z z'=(charge N/r^3)*U z z' := by
    unfold Step.Bker U K curCubeNorm
    rw [intervalIntegral.integral_of_le hL.order,←integral_Icc_eq_integral_Ioc]
    simp_rw [div_eq_mul_inv (r^3)]
    rw [integral_const_mul]
    have he : (fun t=>(L.I.path F.E false t z).1-(L.I.path F.E false t z').1)=
      fun t=>(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1 := rfl
    change charge N/L.I.h*(∫ t in Icc L.I.a L.I.b, (max r ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖^3)⁻¹)=_
    field_simp
  have hq : 0≤charge N/r^3 := by unfold charge; positivity
  refine ⟨O,hO,?_,?_⟩
  · intro i hi
    change (∑ k∈Finset.univ.erase i,L.I.Bker F.E false r (Z i) (Z k))≤C*logScale N^m*(charge N/r^3)
    simp_rw [he]
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hrows i hi) hq).trans_eq (by ring)
  · intro j
    change (∑ i∈Oᶜ.erase j,L.I.Bker F.E false r (Z i) (Z j))≤C*logScale N^m*(charge N/r^3)
    simp_rw [he]
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hcols j) hq).trans_eq (by ring)

end ChaosF.Proofs
