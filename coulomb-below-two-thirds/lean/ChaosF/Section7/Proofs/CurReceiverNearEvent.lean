module
public import ChaosF.Section7.Proofs.CurReceiverAverage
public import ChaosF.Section7.Proofs.CurReceiverRows
public import ChaosF.Section7.Proofs.CurReceiverForceMass
public import ChaosF.Section7.Proofs.CurReceiverScales
public import ChaosF.Section7.Proofs.CurCapScale
public import ChaosF.Section2.Proofs.ExtKernel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem cur_receiver_near_event (P : Prof) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Bs : ℕ→ℝ)
    (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ F : Pred,∀ N≥N₀,∀ L : Restart N,∀ Λ,
      F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL → F.E.ε N≤rCur L/16 →
      ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a) G ∧
        ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          ∀ i∉O, (∑ j∈Finset.univ.erase i, ∫ t in Icc L.I.a L.I.b,
            ‖outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i j t).1 -
              outForce χ F.E.ζ (F.E.ε N) (scD N*likelihoodScale N^(1/3:ℝ)) (F.rel L.I.a Z i j t).1‖)
            ≤ C*logScale N^m*L.I.h/(rCur L)^2 := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun F N _ L Λ hF _ _ _=>(hCf hF.env.data.C_pos).elim⟩
  obtain ⟨C,hC,m,No,ho⟩ := cur_receiver_rows (α:=Phase) a ha
  obtain ⟨D,hD,Nl,hl⟩ := coarse_laws P hP Bs T pad Cf cf
  let M := 2*RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)
  have hM : 0≤M := by unfold M; exact mul_nonneg (mul_nonneg (by norm_num) (RepulsiveChaos.rhoBound_nonneg hCf.le)) (mul_nonneg (by norm_num) measureReal_nonneg)
  let S := 32+(1+D)*M
  have hS : 0<S := by unfold S; positivity
  refine ⟨C*S,mul_pos hC hS,m,No+Nl,?_⟩
  intro F N hN L Λ hF hL hI hεr
  have hN2 := hF.two
  obtain ⟨hr,hd⟩ := cur_scales_exact hN2 L hI
  let r := rCur L
  let R := scD N*likelihoodScale N^(1/3:ℝ)
  obtain ⟨hrpos,hrR,hR1,hRq,_,_,_,_⟩ := cur_receiver_scales hN2
  rw [←hr] at hrpos hrR hRq
  change 0<r at hrpos
  change r≤R at hrR
  have hRpos : 0<R := hrpos.trans_le hrR
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hh : 0<L.I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  let K := fun x : Pos=>outForce χ F.E.ζ (F.E.ε N) r x-outForce χ F.E.ζ (F.E.ε N) R x
  have hKm : Measurable K := (xt_out_meas hχ hF.env.cut hε r).sub (xt_out_meas hχ hF.env.cut hε R)
  have hKcap (x : Pos) : ‖K x‖≤32/r^2 := by
    refine (norm_sub_le _ _).trans ?_
    have h₁ := (xt_out_le hχ hF.env.cut hε hrpos x).2
    have h₂ := (xt_out_le hχ hF.env.cut hε hRpos x).2
    have hR : 16/R^2≤16/r^2 := div_le_div_of_nonneg_left (by norm_num : 0≤(16:ℝ)) (pow_pos hrpos 2) (pow_le_pow_left₀ hrpos.le hrR 2)
    calc
      _ ≤ 16/r^2+16/R^2 := add_le_add h₁ h₂
      _ ≤ _ := (add_le_add (le_refl (16/r^2)) hR).trans_eq (show 16/r^2+16/r^2=32/r^2 by ring)
  have hKpoint (x : Pos) : ‖K x‖≤2*(‖x‖^2)⁻¹ :=
    (norm_sub_le _ _).trans ((add_le_add (xt_out_le hχ hF.env.cut hε hrpos x).1 (xt_out_le hχ hF.env.cut hε hRpos x).1).trans_eq (by ring))
  have hKzero (x : Pos) (hx : R<‖x‖) : K x=0 := by
    unfold K
    rw [xt_out_eq hχ hF.env.cut hε (by linarith : F.E.ε N≤r/16) hrpos (by linarith : r/2≤‖x‖),
      xt_out_eq hχ hF.env.cut hε (by linarith : F.E.ε N≤R/16) hRpos (by linarith : R/2≤‖x‖),sub_self]
  let K' := fun x : Pos=>r^2*‖K x‖/S
  have hK'm : Measurable K' := (measurable_const.mul hKm.norm).div_const _
  have hK'b (x : Pos) : 0≤K' x ∧ K' x≤1 := by
    refine ⟨by unfold K'; positivity,(div_le_one hS).mpr ?_⟩
    have H := mul_le_mul_of_nonneg_left (hKcap x) (sq_nonneg r)
    rw [show r^2*(32/r^2)=32 by field_simp] at H
    exact H.trans (by unfold S; linarith [mul_nonneg (show 0≤1+D by positivity) hM])
  have hK's (x : Pos) : K' (-x)=K' x := by
    unfold K' K
    rw [xt_out_odd,xt_out_odd]
    congr 2
    rw [show -outForce χ F.E.ζ (F.E.ε N) r x - -outForce χ F.E.ζ (F.E.ε N) R x = -(outForce χ F.E.ζ (F.E.ε N) r x-outForce χ F.E.ζ (F.E.ε N) R x) by abel,norm_neg]
  let μ := F.hatLaw N L.I.a
  obtain ⟨hprob,_,_,hμ⟩ := hl F N L.I.a (by omega) hF μ (Or.inl rfl)
  letI := hprob
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have hmean (t : ℝ) (ht : t∈Icc L.I.a L.I.b) (x : Pos) : ∫ z,K' (x-z.1) ∂markLaw F.E.f t≤r^2*(M*R)/S := by
    have H := cur_receiver_near_mass hF.env.data.toRepulsive (hwin t ht) K hKm R 2 (32/r^2) hRpos.le (by norm_num) hKcap hKpoint hKzero x
    unfold K'
    rw [integral_div,integral_const_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (sq_nonneg r)) hS.le
  let U := fun z z' : Phase=>(1/L.I.h)*∫ t in Icc L.I.a L.I.b,K' ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
  obtain ⟨hUm,hUs,hUb,hUr⟩ := cur_receiver_average L P Bs T pad Cf cf Λ hF hL hh μ (1+D)
    (by positivity) hμ K' hK'm hK'b hK's (r^2*(M*R)/S) (by positivity) hmean
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hqN : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have hsmall : (1+D)*(r^2*(M*R)/S)≤1/(N:ℝ) := by
    rw [le_div_iff₀ hn]
    have hh := (le_div_iff₀ (sq_pos_of_pos hrpos)).mp hRq
    have hh' : (N:ℝ)*(R*r^2)≤1 := (mul_le_mul_of_nonneg_left hh hn.le).trans_eq hqN
    have hSS : (1+D)*M≤S := by unfold S; linarith
    calc
      _ = ((1+D)*M)*((N:ℝ)*(R*r^2))/S := by ring
      _ ≤ S*1/S := div_le_div_of_nonneg_right (mul_le_mul hSS hh' (by positivity) hS.le) hS.le
      _ = _ := by field_simp
  obtain ⟨G,hGm,hGp,hG⟩ := ho N (by omega) hN2 μ U hUm hUs hUb (fun z=>(hUr z).trans hsmall)
  refine ⟨G,⟨hGm,by simpa only [one_mul] using hGp⟩,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hrows,_⟩ := hG Z hZ
  have hS1 : 1≤S := by unfold S; linarith [mul_nonneg (show 0≤1+D by positivity) hM]
  have hp : 0≤likelihoodScale N := Real.rpow_nonneg hn.le _
  have hCL : C*logScale N^m*likelihoodScale N≤C*S*logScale N^m*likelihoodScale N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hS1) (pow_nonneg (zero_le_one.trans (mid_logScale_one_le N hN2)) _)) hp
  refine ⟨O,hO.trans hCL,?_⟩
  intro i hi
  have he (j : Fin N) : (∫ t in Icc L.I.a L.I.b,‖K (F.rel L.I.a Z i j t).1‖)=
      (L.I.h*S/r^2)*U (Z i) (Z j) := by
    unfold U K'
    rw [integral_div,integral_const_mul]
    change _=(L.I.h*S/r^2)*(1/L.I.h*((r^2*∫ t in Icc L.I.a L.I.b,‖K (F.rel L.I.a Z i j t).1‖)/S))
    field_simp
  change (∑ j∈Finset.univ.erase i, ∫ t in Icc L.I.a L.I.b,‖K (F.rel L.I.a Z i j t).1‖)≤_
  simp_rw [he,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hrows i hi) (by positivity)).trans_eq (by ring)

end ChaosF.Proofs
