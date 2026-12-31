module
public import RieszChaos.ProofsB.SignCore.SgePathMajorizes
public import RieszChaos.ProofsB.SignCore.SgeDetIndependent
public import RieszChaos.ProofsB.S5.Base.S5RegularityReduction

@[expose] public section
open Set Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Higher mark derivatives of the scaled independent path have a uniform cap.
The order-one estimate uses the variational scaling, while each higher
derivative can use the crude norm of the scaling maps. -/
theorem sge_path_seed_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f) (J : ℕ)
    (hreg : CharacteristicHigherRegularity α T f flow.Φ J) (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ s ∈ Icc 0 T, ∀ p : Fin N,
      ∀ (x : Config N) (weight : Sym2 (Fin N) → ℝ), (∀ a, 0 ≤ weight a) →
      SgePathMajorizes weight J 0 B (signH row N) p x
        (sgePathCoordinates row (fun r Z => independentPath flow.Φ s r (Z p))) := by
  classical
  obtain ⟨C, hC, hCbd⟩ := sge_det_independent_bound hf flow
  let K (j : ℕ) : ℝ := if hj : 1 ≤ j ∧ j ≤ J then Classical.choose (hreg.deriv_bound j hj.1 hj.2) else 0
  have hK (j : ℕ) : 0 ≤ K j := by
    dsimp [K]
    split_ifs with hj
    · exact (Classical.choose_spec (hreg.deriv_bound j hj.1 hj.2)).1
    · exact le_rfl
  let B := 1 + C + ∑ j ∈ range (J+1), K j
  have hsum : 0 ≤ ∑ j ∈ range (J+1), K j := sum_nonneg fun j _ => hK j
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨B, hB, fun {N} hN s hs p x weight hweight => ?_⟩
  let b := signBPrime row N
  let h := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos' row hN
  have hh₁ : h ≤ 1 := signH_le_one' row hrow hN
  have hbh : b ≤ h := (signBPrime_le_signB_le_signH row hrow hN).1.trans
    (signBPrime_le_signB_le_signH row hrow hN).2
  have hsq : b ≤ h^2 := by
    have hN₀ : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    change (N : ℝ)^(-(row.bPrime : ℝ)) ≤ ((N : ℝ)^(-(row.h : ℝ)))^2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hN₁
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  let G (r : ℝ) := scaledPath b h (fun v z => independentPath flow.Φ s v z) r
  have hG (r : ℝ) (hr : r ∈ Icc 0 h) : ContDiff ℝ J (G r) := by
    have hsr : s+r ∈ profileTimeInterval T := ⟨add_nonneg hs.1 hr.1, by linarith [hs.2,hr.2]⟩
    have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have h := (scalePhaseCLM b h).contDiff.comp
      ((hreg.contDiff (s+r) hsr s hs').comp (unscalePhaseCLM b h).contDiff)
    exact h
  intro r hr j hj hjJ a
  have hbound : ‖iteratedFDeriv ℝ j (G r) (x p)‖ ≤ B := by
    by_cases he : j = 1
    · subst j
      rw [norm_iteratedFDeriv_one]
      exact (hCbd s hs b h hb hh hh₁ r hr (x p)).trans (by dsimp [B]; linarith)
    have hj₂ : 2 ≤ j := by omega
    let L := scalePhaseCLM b h
    let U := unscalePhaseCLM b h
    let P := flow.Φ (s+r) s
    have hsr : s+r ∈ profileTimeInterval T := ⟨add_nonneg hs.1 hr.1, by linarith [hs.2,hr.2]⟩
    have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hd := hreg.contDiff (s+r) hsr s hs'
    have hj' : (j : WithTop ℕ∞) ≤ (J : WithTop ℕ∞) := by exact_mod_cast hjJ
    have hKbd : ‖iteratedFDeriv ℝ j P (U (x p))‖ ≤ K j := by
      simpa [K, hj, hjJ, P] using
        (Classical.choose_spec (hreg.deriv_bound j hj hjJ)).2 (s+r) hsr s hs' (U (x p))
    have hU := norm_unscalePhaseCLM_le hb hh hh₁
    have hL := norm_scalePhaseCLM_le hb hh hh₁
    have hp : (b/h)^j ≤ b := by
      refine (pow_le_pow_of_le_one (div_nonneg hb.le hh.le) ((div_le_one hh).mpr hbh) hj₂).trans ?_
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hh)]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hsq hb.le
    change ‖iteratedFDeriv ℝ j (L ∘ (P ∘ U)) (x p)‖ ≤ _
    rw [L.iteratedFDeriv_comp_left (hd.comp U.contDiff).contDiffAt hj',
      U.iteratedFDeriv_comp_right hd (x p) hj']
    have hpre := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j P (U (x p))) (fun _ : Fin j => U)
    have hpre' : ‖(iteratedFDeriv ℝ j P (U (x p))).compContinuousLinearMap (fun _ => U)‖ ≤
        K j * b := by
      refine hpre.trans ?_
      rw [prod_const, card_univ, Fintype.card_fin]
      exact mul_le_mul hKbd ((pow_le_pow_left₀ (norm_nonneg _) hU _).trans hp)
        (pow_nonneg (norm_nonneg _) _) (hK j)
    calc
      _ ≤ ‖L‖ * (K j * b) := (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul_of_nonneg_left hpre' (norm_nonneg _))
      _ ≤ (1/b) * (K j * b) := mul_le_mul_of_nonneg_right hL (mul_nonneg (hK j) hb.le)
      _ = K j := by field_simp [hb.ne']
      _ ≤ B := (single_le_sum (fun k _ => hK k) (mem_range.mpr (by omega))).trans
        (le_add_of_nonneg_left (by positivity))
  exact sge_path_base_graph (hG r hr |>.of_le (by exact_mod_cast hjJ)) weight hweight 0 p x
    (fun k => ((a k).1, (a k).2.val)) (fun k => (a k).2.property) (zero_le_one.trans hB) hbound

#print axioms sge_path_seed_uniform

end RieszChaos.ProofsB
