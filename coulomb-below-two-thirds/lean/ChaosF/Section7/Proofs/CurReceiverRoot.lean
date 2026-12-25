module
public import ChaosF.Section7.Proofs.CurReceiverBker
public import ChaosF.Section7.Proofs.CurReceiverDisplacement
public import ChaosF.Section7.Proofs.CurReceiverNearEvent
public import ChaosF.Section7.Proofs.CurReceiverFarEvent
public import ChaosF.Section7.Proofs.CurReceiverPrefix
public import ChaosF.Section7.Proofs.CurReceiverPrimitive
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
theorem cur_receivers_proof (P : Prof) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ) (ha : 0<a) (Cl : ℝ) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧ ∀ Zh ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ i, i ∉ O →
        (∀ j, ∀ t ∈ Icc L.I.a L.I.b, ‖Tcur F L χ Zh i j t‖ + L.I.h * ‖deriv (Tcur F L χ Zh i j) t‖ ≤ C * logScale N ^ m * dCur L) ∧
        ∑ k ∈ Finset.univ.erase i, L.I.Bker F.E false (rCur L) (Zh i) (Zh k) ≤ C * logScale N ^ m * (charge N / rCur L ^ 3) ∧
        ∀ k, ∑ i ∈ (Finset.univ \ O).erase k, L.I.Bker F.E false (rCur L) (Zh i) (Zh k) ≤ C * logScale N ^ m * (charge N / rCur L ^ 3) := by
  obtain ⟨Cb,hCb,mb,Nb,hb⟩ := cur_receiver_bker_event P hP Bs T pad Cf cf (a+2) (by positivity)
  obtain ⟨Cn,hCn,mn,Nn,hn⟩ := cur_receiver_near_event P hP χ hχ Bs T pad Cf cf (a+2) (by positivity)
  obtain ⟨Cf',hCf',Nf,hf⟩ := cur_receiver_far_event P hP χ hχ Bs T pad Cf cf (a+2) (by positivity)
  obtain ⟨Nε,hNε⟩ := cap_small_power (318940*eta) (1/16) (by norm_num [eta]) (by norm_num)
  let m := max mb mn
  let C := 2*(Cb+Cn+Cf'+16)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,m,Nb+Nn+Nf+Nε,?_⟩
  intro F N L hN hF hL hI
  have hN2 := hF.two
  have hnpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hlog := mid_logScale_one_le N hN2
  have hLb : logScale N^mb≤logScale N^m := pow_le_pow_right₀ hlog (le_max_left _ _)
  have hLn : logScale N^mn≤logScale N^m := pow_le_pow_right₀ hlog (le_max_right _ _)
  have hLm : 1≤logScale N^m := one_le_pow₀ hlog
  obtain ⟨hr,hd⟩ := cur_scales_exact hN2 L hI
  let r := rCur L
  let R := scD N*likelihoodScale N^(1/3:ℝ)
  let h := L.I.h
  let q := charge N
  have hrpos : 0<r := by unfold r; rw [hr]; positivity
  have hh : 0<h := by unfold h; rw [hI.1]; exact Real.rpow_pos_of_pos hnpos _
  have hq : 0≤q := by unfold q charge; positivity
  obtain ⟨_,hrR,_,hRq,_,_,_,_⟩ := cur_receiver_scales hN2
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hnpos _
  have hεr : F.E.ε N≤r/16 := by
    unfold r
    rw [hr,show F.E.ε N=(N:ℝ)^(-F.E.β) from rfl]
    calc
      _ ≤ (N:ℝ)^(-(700000*eta)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hF.env.beta.1,show 700000*eta=7/10 by norm_num [eta]])
      _ = (N:ℝ)^(-(318940*eta))*(N:ℝ)^(-381060*eta) := by rw [←Real.rpow_add hnpos]; congr 1; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hNε N (by omega)) (Real.rpow_nonneg hnpos.le _)).trans_eq (by ring)
  obtain ⟨Gb,hGb,hGb'⟩ := hb F N (by omega) L (Cl*logScale N^ml) hF hL hI
  obtain ⟨Gn,hGn,hGn'⟩ := hn F N (by omega) L (Cl*logScale N^ml) hF hL hI hεr
  obtain ⟨Gf,hGf,hGf'⟩ := hf F N (by omega) L (Cl*logScale N^ml) hF hL hI hεr
  let μ := Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a
  refine ⟨(Gb∩Gn)∩Gf,⟨(hGb.1.inter hGn.1).inter hGf.1,?_⟩,?_⟩
  · rw [compl_inter,compl_inter,one_mul]
    have hb' : μ Gbᶜ≤ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N)) := by simpa only [one_mul] using hGb.2
    have hn' : μ Gnᶜ≤ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N)) := by simpa only [one_mul] using hGn.2
    have hf' : μ Gfᶜ≤ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N)) := by simpa only [one_mul] using hGf.2
    have hbn : μ (Gbᶜ∪Gnᶜ)≤ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
      (measure_union_le _ _).trans ((add_le_add hb' hn').trans (confidence_two (by linarith : a+1+1≤a+2) hp))
    have hff : μ Gfᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) := hf'.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [show 0≤likelihoodScale N by positivity])))
    exact (measure_union_le _ _).trans ((add_le_add hbn hff).trans (confidence_two le_rfl hp))
  · intro Z hZ
    obtain ⟨Ob,hOb,hrows,hcols⟩ := hGb' Z hZ.1.1
    obtain ⟨On,hOn,hnear⟩ := hGn' Z hZ.1.2
    let O := Ob∪On
    have hcard : (O.card:ℝ)≤Cb*logScale N^mb*likelihoodScale N+Cn*logScale N^mn*likelihoodScale N :=
      (by unfold O; exact_mod_cast Finset.card_union_le Ob On : (O.card:ℝ)≤Ob.card+On.card).trans (add_le_add hOb hOn)
    refine ⟨O,hcard.trans ?_,?_⟩
    · have H := add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLb hCb.le) (zero_le_one.trans hp))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLn hCn.le) (zero_le_one.trans hp))
      refine H.trans ?_
      unfold C
      nlinarith [show 0≤logScale N^m*likelihoodScale N by positivity]
    · intro i hi
      have hiB : i∉Ob := fun hh=>hi (Finset.mem_union_left _ hh)
      have hiN : i∉On := fun hh=>hi (Finset.mem_union_right _ hh)
      have hscaleB : Cb*logScale N^mb≤C*logScale N^m :=
        (mul_le_mul_of_nonneg_left hLb hCb.le).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
      have hBker0 (z z' : Phase) : 0≤L.I.Bker F.E false r z z' := by
        unfold Step.Bker
        rw [intervalIntegral.integral_of_le hL.order]
        exact mul_nonneg (div_nonneg hq hh.le) (integral_nonneg fun _=>by positivity)
      refine ⟨?_,(hrows i hiB).trans (mul_le_mul_of_nonneg_right hscaleB (by positivity)),?_⟩
      · intro j t ht
        have H := cur_receiver_displacement L P χ hχ Bs T pad Cf cf (Cl*logScale N^ml) Cf' (Cn*logScale N^mn) hF hL hI hCf'
          (mul_pos hCn (pow_pos (lt_of_lt_of_le zero_lt_one hlog) _)) Z i (hGf' Z hZ.2 i) (hnear i hiN) j t ht
        refine H.trans ?_
        have hcoeff : 2*(Cf'+Cn*logScale N^mn+16)≤C*logScale N^m := by
          unfold C
          nlinarith [mul_le_mul_of_nonneg_left hLn hCn.le,
            mul_le_mul_of_nonneg_left hLm hCf'.le,mul_le_mul_of_nonneg_left hLm (by norm_num : 0≤(16:ℝ))]
        exact mul_le_mul_of_nonneg_right hcoeff (by unfold dCur charge; positivity)
      · intro k
        have hsub : (Finset.univ\O).erase k⊆(Finset.univ\Ob).erase k :=
          Finset.erase_subset_erase _ (fun x hx=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hxB=>(Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxB)⟩)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>hBker0 _ _)).trans
          ((hcols k).trans (mul_le_mul_of_nonneg_right hscaleB (by positivity)))

end ChaosF.Proofs
