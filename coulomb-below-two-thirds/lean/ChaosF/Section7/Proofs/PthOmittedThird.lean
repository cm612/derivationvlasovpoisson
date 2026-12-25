module

public import ChaosF.Section7.Proofs.PthShortLog
public import ChaosF.Section7.Proofs.PthShortRetained
public import ChaosF.Section7.Proofs.PthLargeWork
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.PthShiftSmall

public import ChaosF.Section7.Proofs.PthThirdConstants
public import ChaosF.Section7.Proofs.PthThirdGain
public import ChaosF.Section7.Proofs.PthThirdDeletion
public import ChaosF.Section7.Proofs.PthThirdDenseSum
public import ChaosF.Section7.Proofs.PthThirdRetained
public import ChaosF.Section7.Proofs.PthThirdSplit
public import ChaosF.Section7.Proofs.PthMultTubeScale

/-! # Missing impulses at a third label (L7955–8036) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_omitted_third (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => scTau N * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k *
      ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ k := by
  intro c₀ Cl ml m₁ hc₀
  let G := 1 + Real.exp (max 1 Cf)
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨K₀,min c₂ ((1/8)/G),lt_min hc₂ (by positivity),?_⟩
  intro K hK e he
  have hg : G * e ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hG).mp (he.2.trans (min_le_right _ _))
  obtain ⟨κ₀,Ct₀,mt₀,htest⟩ := hstep K hK e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  refine ⟨max κ₀ 2,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  have hk : 2 ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := htest κ ((le_max_left _ _).trans hκ) Ct hCt mt hmt c₁ C₁ m₂ hc₁
  let A := 224 * (2 + max 0 (Bs 0)) * (4 * |Cf|)
  have hA : 0 ≤ A := by unfold A; positivity
  let D := 128 * A * (3 + 2 * |Cf|) * |C₁|^2
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨Na,ha⟩ := pth_short_gain D Cl ml (2 + m₂*2) hD
  obtain ⟨Nb,hb⟩ := pth_short_gain (256 * 80000 * (2 + |Cf|) * |C₁|^3) Cl ml (2 + m₂*3)
    (by positivity)
  obtain ⟨Nr,hr⟩ := cap_small_power cq (1/32) hcq (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  obtain ⟨Nk,hprobe⟩ := probe_scales Cf κ (by linarith) Bs
  obtain ⟨Ne,hcore⟩ := miss_core_small
  obtain ⟨Nl,hlog⟩ := pth_short_log Cf
  obtain ⟨Nt,htube⟩ := pth_mult_tube_scales Cf
  obtain ⟨Nx,hx⟩ := pth_third_scales
  obtain ⟨Ny,hy⟩ := pth_third_gain Cl C₁ ml m₂
  refine ⟨1 + D, 1/10000, by positivity, by norm_num, 2 + m₂*2,Na+Nb+Nr+Ns+Nk+Ne+Nl+Nq+Nt+Nx+Ny,?_⟩
  intro F N L Z U S₀ S hN hF h
  have hn := (hF false).two
  have hE := (hF false).env
  have ht : L.I.InTime F.E.T :=
    ⟨(hF false).ok.start.trans h.ok.start,h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF false).ok.stop),h.ok.len⟩
  have hscale : L.I.Scales := by
    rcases h.ok.level with ho|hi
    · exact .inr (.inl ⟨ho.1,ho.2.1⟩)
    · exact .inl ⟨hi.1,hi.2.1⟩
  obtain ⟨hh,hh₁,hd,hdh,_⟩ := miss_step_scales L.I hn hscale
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h :=
    (mul_le_of_le_one_left hd.le (Real.rpow_le_one_of_one_le_of_nonpos hn₁
      (neg_nonpos.mpr hc₀.le))).trans hdh
  have hed : F.E.ε N ≤ L.I.d / 4 :=
    (hcore N (by omega) hn F.E.β hE.beta L.I hscale).trans (by linarith)
  have hP₀ := (show 0 < likelihoodScale N by unfold likelihoodScale; positivity).trans_le h.ok.allow.1
  have hΛ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.missing) hP₀
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hg',hM⟩ := hlog N (by omega)
  obtain ⟨C,hC,hcov⟩ := pth_short_centers F L Z P Bs T pad Cf cf _ hn hF h ht hh hh₁
  obtain ⟨hx₁,hx₂⟩ := hx N (by omega) hn
  obtain ⟨R,hR,hp,hv⟩ := pth_third_contacts F L Z P Bs T pad Cf cf _ hn hF h.ok h.sol S K e
    he.1.le hg ((htube N (by omega) hn).2.2.2.2.2) hx₁ hx₂
  have hl := zero_lt_one.trans_le (st_logScale_one hn)
  have hC₁ := nonneg_of_mul_nonneg_left hΛ (pow_pos hl _)
  have hΛ₀ : 0 ≤ Cl * logScale N ^ ml := by
    have hc : 0 < hc L.I.h N := by
      have hn₀ := zero_lt_one.trans_le hn₁
      exact lt_min hh (mul_pos (Real.rpow_pos_of_pos hn₀ _)
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn₀ _) _))
    have hp₀ : 0 < pPlus L.I.h N := by
      have hn₀ := zero_lt_one.trans_le hn₁
      exact mul_pos (Real.rpow_pos_of_pos hn₀ _) (by unfold muPlus; positivity)
    exact nonneg_of_mul_nonneg_left (hP₀.le.trans h.ok.allow.2) hp₀
  have hpow : 0 ≤ powScale 20000 N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨pth_third_drop F L Z S C R,fun _ _ h' => Or.symm h',?_,?_⟩
  · intro b
    have hq := hQ F N L Z U S₀ S (by omega) hF h
    obtain ⟨hsmall,_,hR'⟩ := hs N (by omega) hn
    have hr' := hr N (by omega)
    refine le_trans ?_ (add_le_add le_rfl (pth_third_tiny hn L hh.le))
    refine (pth_third_deletion F L Z U χ P Bs T pad Cf cf hP hn hF h ht hh hh₁ hδ
      hg' hΛ A hA C b ?_ R hR hp).trans (pth_third_cost_const L hn F A Cf C₁ m₂ hA hP₀.le
        hh hΛ C hC (ha N (by omega) hn L.I hscale hP₀.le h.ok.allow.2 _ (by positivity) ?_))
    · intro i hi j hj hij
      exact pth_large_work F L Z U P Bs T pad Cf cf _ κ cq hP hn hF h.ok h.sol
        hk hr' hsmall hR' b i j hij (hq i hi j hj hij)
    · have hL : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
      have hs₀ : 0 ≤ powScale (-20000) N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact (pth_third_drop_scale hn L.I hscale).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hs₀)
          (mul_nonneg hL hh.le))
  · intro b z hz
    let Q := Kept F L Z K e S (pth_third_drop F L Z S C R)
    let M (k : Fin N) := ∑ a : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ k
    have hcharge : 0 ≤ charge N := by unfold charge; positivity
    have hw (i j : Fin N) : 0 ≤ pth_W F L Z U κ b z i j := by
      unfold pth_W Ww
      split <;> positivity
    have hm (k) : 0 ≤ M k := Finset.sum_nonneg fun a _ =>
      pth_third_miss_nonneg L.I F.E Z _ a S₀ k ht.order
    have hA' : 0 ≤ scTau N ^ 2 / powScale 19000 N :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine le_trans ?_ (hy N (by omega) hn L hh.le hC₁)
    refine pth_third_split S Q (pth_W F L Z U κ b z) (pth_third_T F L Z b) M _ _ _ _ hw hm hτ hA'
      (pth_third_dense_sum F L Z U χ P Bs T pad Cf cf hn hF h ht hh hh₁ hΛ₀ hΛ b z hz Q) ?_
    refine le_trans ?_ (pth_third_sum_const L Cf C₁ m₂ z hC₁
      (hb N (by omega) hn L.I hscale hP₀.le h.ok.allow.2 _ (by positivity) ?_))
    · exact pth_third_retained F L Z χ P Bs T pad Cf cf hF hχ hn ht hh hh₁ hd hdh hed
        (pth_short_radius hn L.I hscale) hδ hg' hM h hcov hΛ K e b z hz hscale R hR hp hv
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact pth_short_column_scale hn L.I hscale F.E hE.beta z hz.1

end ChaosF.Proofs
