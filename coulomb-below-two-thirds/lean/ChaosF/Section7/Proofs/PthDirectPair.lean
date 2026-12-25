module

public import ChaosF.Section7.Proofs.PthDirectPoint
public import ChaosF.Section7.Proofs.PthDirectSum
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.PthShiftSmall

/-! # Direct force of a kept partner, L8300–8334 -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_direct_pair (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back z i j => sSup (insert 0 ((fun t => dirImp F L Z i j t) '' {t ∈ Icc L.I.b L.T' | ‖yv F L Z U back i j t‖ ≤ κ * z})) := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨max K₀ 1,c₂,hc₂,?_⟩
  intro K hK c' hc'
  obtain ⟨κ₀,Ct₀,mt₀,hk⟩ := hstep K ((le_max_left _ _).trans hK) c' hc'
  refine ⟨max κ₀ 0,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := hk κ ((le_max_left _ _).trans hκ) Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨Nr,hr⟩ := cap_small_power c₀ (1/4) hc₀ (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  obtain ⟨Nv,hv⟩ := pth_direct_visit_scale κ
  obtain ⟨Ng,hg⟩ := pth_direct_gain C₁ m₂
  refine ⟨1,1/100,one_pos,by norm_num,0,max 2 (max Nq (max Nr (max Ns (max Nv Ng)))),?_⟩
  intro F N L Z U S₀ S hN hsetup hd
  have hn : 2 ≤ N := by omega
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hh := (pth_regular_flow_scales hn L hd.ok.level).1
  refine ⟨fun _ _ => False,fun _ _ h => h,?_,?_⟩
  · intro b
    have hP' : 0 ≤ L.I.P := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans hd.ok.allow.1
    have hs' : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
    have ht' : 0 ≤ tiny L (1/100) := by unfold tiny likelihoodScale; positivity
    simp
    simpa only [one_div] using add_nonneg (mul_nonneg hP' hs') ht'
  · intro b z hz
    let s := L.I.from' b
    let W := Ww F L b (Z s) (yv F L Z U b) κ z (Icc L.I.b L.T')
    let D := pth_direct_price F L b (Z s)
    have hdirect := (hd.tests b).strong.direct z hz
    have hscale : 2 * Cf * scTau N ≤ scBf N / 4 := by
      have hτ : 0 < scTau N := Real.rpow_pos_of_pos hp _
      have hR : 0 < scRf N := Real.rpow_pos_of_pos hp _
      have hb : 0 < scBf N := Real.rpow_pos_of_pos hp _
      linarith [(hs N (by omega) hn).1,show 0 ≤ scRf N / scTau N by positivity]
    have hw (i j) : 0 ≤ W i j := by
      have hq : 0 ≤ charge N := by unfold charge; positivity
      unfold W Ww
      split <;> positivity
    have he := pth_direct_price_nonneg F L Z P Bs T pad Cf cf _ b (hsetup b) hd.ok
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hdirect (by norm_num : (0:ℝ) ≤ 576)).trans
      (hg N (by omega) hn L hh.le))
    refine pth_direct_sum S (Kept F L Z K c' S (fun _ _ => False))
      (fun i j => scRdir N ≤ L.I.pr F.E b (Z s i) (Z s j)) W
      (pth_direct_sup F L Z U b κ z) D ?_ hw he ?_
    · intro i _ j _ hij
      have hdir : 0 ≤ scRdir N := by unfold scRdir scRf powScale; positivity
      exact (le_mul_of_one_le_left hdir ((le_max_right _ _).trans hK)).trans (hij.2.2.direct b)
    · intro i hi j hj hkeep hw'
      obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
      obtain ⟨_,_,_,hq⟩ := hQ F N L Z U S₀ S (by omega) hsetup hd i hi j hj' hji.symm (hkeep.2.1 false).1
      refine pth_direct_point F L Z U P Bs T pad Cf cf hd b (hsetup b) hscale
        ((le_max_right _ _).trans hκ) (hv N (by omega) hn L hd.ok.level)
        (hr N (by omega)) hz.2 i j hi hj' hji.symm ?_ hw'
      intro t ht
      exact (hq t ht).2.1.trans (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr hcq.le)))

end ChaosF.Proofs
