module
public import ChaosF.Section7.Proofs.OutOHatFourFixed
public import ChaosF.Section7.Proofs.OutOHatFourTrim
public import ChaosF.Section7.Proofs.OutOHatFourRadius
public import ChaosF.Section7.Proofs.OutOHatFourGrid
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.HatTestsCoarse
public import ChaosF.Section7.Proofs.CurShiftJointMaps
public import ChaosF.Section7.Proofs.MatrixRadiusGrid
public import ChaosF.Section7.Proofs.MatrixGridConfidence

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem out_o_hat_four_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A _ S₀ S => RList F L false Z Λ S₀ →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        matrixTripleSum S
          (fun i j => Ww F L false Z y κ z (Icc L.I.b L.T') i j)
          (Tw F L false Z (Icc F.α F.θ))
          (fun i j k => ∑ l ∈ ((S₀.erase i).erase j).erase k, out_o_mat_near F L false (Z j) (Z l)) ≤
          A * (L.nn * scTau L.nn ^ 3 * L.I.h * rr L) := by
  intro Cl ml Ct mt
  obtain ⟨Cco,hCco,mco,Nco,hco⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl (a+1) (by linarith)
  obtain ⟨Dρ,Dh,hDρ,hDh,Ns,hsetup⟩ := out_o_hat_five_setup P hP Bs T pad Cf cf κ Cco mco (by linarith) χ hχ
  obtain ⟨C,hC,N₀,hEvent⟩ := out_o_hat_four_scaled_event P hP Bs T pad Cf cf κ χ hχ Dρ Dh hDρ hDh
  let K := 2*Real.exp 1+8
  let D := 16*(2*(a+1)+31)*K*(2+|Cl|)
  let M := max (ml+2) (max mco 3)
  have hK : 0<K := by unfold K; positivity
  have hD : 0<D := by unfold D; positivity
  refine ⟨D+4*K*C+Cco, 1, by positivity, one_pos, M, N₀+Ns+Nco+3, ?_⟩
  intro F N L hN hF hout
  let Λ := Cl*logScale N^ml
  let B := out_o_hat_mask_bound N Cco mco
  let μ := curJointLaw F N L.I.a
  obtain ⟨R,hR,hvalid,hcover⟩ := matrix_radius_grid N hF.two F.E hF.env.beta
  have hs := hsetup F N L (by omega) hF ⟨Λ,hout⟩
  let X := N*scTau N^3*L.I.h*rr L
  let U := fun (z : ℝ) (p : Config N×(Fin N→Pos)) (t : Fin 4→Fin N) => out_o_hat_four_actual F L χ κ z B t p
  let Q := fun (k : ℕ) (z : ℝ) (p : Config N×(Fin N→Pos)) =>
    ∀ w : (Fin 4→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ t∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w t*U z p t≤J)→
        ∑ t,w t*U z p t≤2*Real.exp 1*(C*logScale N^3*X)+2*(k:ℝ)*4*J
  obtain ⟨k,hk,hkmax,G,hG,hGrid⟩ := out_o_hat_four_grid_confidence hF.two (2*(a+1)) (by linarith) R hR μ Q
    (fun k hk z hz => by
      obtain ⟨G,hG,hp,hZ⟩ := hEvent F N L Cco mco (by omega) hF hout hs z (hvalid z hz) k hk
      exact ⟨G,hG,hp.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(k:ℝ))])),hZ⟩)
  let V : Set (Fin N → Pos) := {ξ | ∀ i, ‖ξ i‖≤1}
  have hV : MeasurableSet V := by
    rw [show V = ⋂ i : Fin N, {ξ : Fin N→Pos | ‖ξ i‖≤1} by ext; simp [V]]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  have hunit : μ {p : Config N×(Fin N→Pos) | p.2 ∉ V}=0 :=
    cur_joint_unit L.I.a P hP Bs T pad Cf cf hF hs.hat hs.off hs.off_unit
  let H := Gᶜ ∪ {p : Config N×(Fin N→Pos) | p.2 ∉ V}
  have hH : MeasurableSet H := hG.1.compl.union (hV.compl.preimage measurable_snd)
  have hmeasure : μ H ≤ ENNReal.ofReal (Real.exp (-2*(a+1)*likelihoodScale N)) := by
    unfold H
    refine (measure_union_le _ _).trans ?_
    rw [hunit, add_zero]
    simpa only [one_mul, neg_mul] using hG.2
  have hgood := cur_offgood_of_joint L.I.a (a+1) P hP Bs T pad Cf cf hF hs.hat hs.off H hH
    (fun Zh ξ => ξ ∈ V ∧ ∀ z∈R, Q k z (Zh,ξ)) (fun Zh ξ hh => by
      have hG' : (Zh,ξ)∈G := by
        by_contra hn
        exact hh (Or.inl hn)
      have hV' : ξ∈V := by
        by_contra hn
        exact hh (Or.inr hn)
      exact ⟨hV', hGrid _ hG'⟩) hmeasure
  obtain ⟨Gco,hGco,hcoarse⟩ := hco F N L.I.a (by omega) hF
  have hcoOff : F.OffGood N L.I.a (a+1) (fun Zh _ => Zh∈Gco) := by
    refine ⟨Gco ×ˢ Set.univ,hGco.1.prod MeasurableSet.univ,fun p hp=>hp.1,Gco,hGco.1,?_,?_⟩
    · simpa only [one_mul] using hGco.2
    · intro Zh hZh
      have he : {ξ : Fin N→Pos | (Zh,ξ) ∉ Gco ×ˢ Set.univ}=∅ := by ext ξ; simp [hZh]
      rw [he,measure_empty]
      exact zero_le
  refine arr_hat_mono (arr_hat_inter (a:=a) (tut_log_le_p N (by omega)).2 hgood hcoOff) ?_
  intro Zh ξ h
  have hξ : ∀ i,‖ξ i‖≤1 := h.1.1
  obtain ⟨Sc,hSc⟩ := hcoarse Zh h.2
  let Z := shift Zh ξ
  let yy := arr_hat_y F L χ Zh Z
  dsimp only
  intro S₀ hprice _
  have hlog := prc_logScale_ge_one hF.two
  have hlog0 := zero_le_one.trans hlog
  have hp : 0≤likelihoodScale N := Real.rpow_nonneg (by positivity) _
  have hceil : (1+(⌈Λ⌉₊:ℝ)) ≤ (2+|Cl|)*logScale N^ml := by
    have hbound : Λ ≤ |Cl| *logScale N^ml := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hlog0 _)
    have habs : 0≤|Cl| *logScale N^ml := by positivity
    have H := (Nat.ceil_lt_add_one habs).le
    have HP : 1 ≤ logScale N^ml := one_le_pow₀ hlog
    have hceil₀ : (⌈Λ⌉₊:ℝ) ≤ (⌈(|Cl| * logScale N^ml)⌉₊:ℝ) := by
      exact_mod_cast Nat.ceil_mono hbound
    linarith only [hceil₀, H, HP]
  let A := fun S : Finset (Fin N) => Finset.univ.filter (fun t : Fin 4→Fin N =>
    (∀ q,t q∈S₀) ∧ t 0∈S ∧ t 1∈S ∧ t 2∈S ∧
      (t 0≠t 3 ∧ L.I.pr F.E false (Z (t 0)) (Z (t 3)) ≤ rr L))
  let Del := (1+(⌈Λ⌉₊:ℝ))*(4*K*k)
  obtain ⟨O,hcard,hDel⟩ := matrix_grid_deletion R Del
    (fun y O => ∀ S⊆S₀\O, ∑ t∈A S,U y (Zh,ξ) t ≤ K*(C*logScale N^3*X))
    (fun y hy => by
      have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
      have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
      have hh := (arr_rep_time hF.two hout.1).1
      have hr : 0<rr L := (out_o_mat_radius hn L hout.2.1) ▸ Real.rpow_pos_of_pos hn _
      have hX : 0<C*logScale N^3*X := by unfold X; positivity
      exact out_o_hat_four_trim F L Z hF.two hout.1 S₀ Λ hprice _ (fun t=>out_o_hat_four_actual_nonneg F L χ κ y B t (Zh,ξ))
        _ k hX hk (h.1.2 y hy))
  refine ⟨O ∪ Scᶜ,?_,?_⟩
  · have hcardU : ((O ∪ Scᶜ).card:ℝ)≤(O.card:ℝ)+(Scᶜ.card:ℕ) := by exact_mod_cast Finset.card_union_le O Scᶜ
    have hBase : (O.card:ℝ)≤ D*logScale N^M*likelihoodScale N := by
      have hB : 0≤Del := by unfold Del; positivity
      calc
        _ ≤ (R.card:ℝ)*Del := hcard
        _ ≤ (4*logScale N)*Del := mul_le_mul_of_nonneg_right hR hB
        _ ≤ (4*logScale N)*((2+|Cl|)*logScale N^ml*(4*K*((2*(a+1)+31)*likelihoodScale N*logScale N))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold Del
          exact mul_le_mul hceil (mul_le_mul_of_nonneg_left hkmax (by positivity))
            (by positivity) (by positivity)
        _ = D*logScale N^(ml+2)*likelihoodScale N := by unfold D; rw [pow_add]; ring
        _ ≤ D*logScale N^M*likelihoodScale N := by
          gcongr
          exact le_max_left _ _
    have hSc' : ((Scᶜ).card:ℝ)≤Cco*logScale N^M*likelihoodScale N := hSc.missing.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog ((le_max_left mco 3).trans (le_max_right _ _))) hCco.le) hp)
    have hcoeff : D+Cco≤D+4*K*C+Cco := by linarith [show 0≤4*K*C by positivity]
    refine hcardU.trans ((add_le_add hBase hSc').trans ?_)
    calc
      _ = (D+Cco)*logScale N^M*likelihoodScale N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hlog0 _)) hp
  intro S hS _ z hz
  obtain ⟨y,hy,hzy,hyz⟩ := hcover z hz
  obtain ⟨O',hO',hybound⟩ := hDel y hy
  have hSS : S ⊆ S₀ := fun i hi => (mem_sdiff.mp (hS hi)).1
  have hSS' : S⊆S₀\O' := fun i hi => mem_sdiff.mpr ⟨hSS hi, fun H => (mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ (hO' H))⟩
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hSSc (i : Fin N) (hi : i∈S) : i∈Sc := by
    simpa using (fun hi' => (mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ hi') : i ∉ Scᶜ)
  have hmask (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S)
      (hf : Fine F L false Z yy κ z (Icc L.I.b L.T') i j) : hatMatrixMask F L B i j Zh := by
    have H : Fine F L false Z yy κ z (Icc L.I.b L.T') j i :=
      (show Fine F L false Z yy κ z (Icc L.I.b L.T') i j ↔ _ from
        hat_tests_fine_symm (F:=F) L χ Zh Z κ z i j _).mp hf
    exact (hs.mask Zh ξ hξ Sc hSc j (hSSc j hj) i (hSSc i hi) z hz H).1
  have hz0 : 0<z := (Real.rpow_pos_of_pos hn _).trans_le hz.1
  have hsum : ∑ t∈A S,U z (Zh,ξ) t ≤ 4*(∑ t∈A S,U y (Zh,ξ) t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => out_o_hat_four_radius F L χ κ z y B (by linarith) hz0 hzy hyz t (Zh,ξ)
  have hX : 0≤X := by
    have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hout.1.level
    have hh := (ht.trans_le hth).le
    have hr : 0<rr L := (out_o_mat_radius hn L hout.2.1) ▸ Real.rpow_pos_of_pos hn _
    unfold X
    positivity
  refine (out_o_hat_four_selected F L χ Zh ξ κ z B S₀ S hprice hSS hξ hmask
    (fun t=>out_o_hat_four_actual_nonneg F L χ κ z B t (Zh,ξ))).trans (hsum.trans ?_)
  refine (mul_le_mul_of_nonneg_left (hybound S hSS') (by norm_num)).trans ?_
  calc
    _ = (4*K*C)*logScale N^3*X := by ring
    _ ≤ (D+4*K*C+Cco)*logScale N^M*X := by
      gcongr
      · linarith
      · exact (le_max_right mco 3).trans (le_max_right _ _)

end ChaosF.Proofs
