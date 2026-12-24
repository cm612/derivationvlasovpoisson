module
public import ChaosF.Section4.Proofs.TubeSelection
public import ChaosF.Section4.Proofs.RatioDwell

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Dyadic upper bound: the low shell costs 2^-J and each other shell is
covered by a threshold event of half its upper weight. -/
theorem capped_dyadic_majorant (J : ℕ) (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    x ≤ ((2:ℝ)^J)⁻¹ + ∑ j∈range J, if ((2:ℝ)^(j+1))⁻¹≤x then ((2:ℝ)^j)⁻¹ else 0 := by
  induction J with
  | zero => simp; exact hx1
  | succ J ih =>
    rw [sum_range_succ]
    by_cases h : ((2:ℝ)^(J+1))⁻¹≤x
    · rw [if_pos h]
      exact ih.trans (by linarith [show 0≤((2:ℝ)^(J+1))⁻¹ by positivity])
    · rw [if_neg h,add_zero]
      exact (lt_of_not_ge h).le.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => by split_ifs <;> positivity))

set_option maxHeartbeats 600000 in
/-- Weighted finite grid selection. Each row has bounded nonnegative
entries and a small single-label mean. The dyadic omission costs O(L p). -/
theorem capped_grid_selection {α : Type*} [DecidableEq α] (g0 : α) (a : ℝ) (ha : 0<a)
    (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ],
      ∀ (G : Finset α), (G.card:ℝ)≤(N:ℝ)^k → ∀ (W : α → Phase → ℝ), (∀ g, Measurable (W g)) →
      (∀ g z, 0≤W g z ∧ W g z≤1) → ∀ M : ℝ, 0≤M →
      (∀ g, ∫⁻ z, ENNReal.ofReal (W g z) ∂μ ≤ ENNReal.ofReal M) →
      ∃ H : Set (Config N), SampleGood a 1 (Measure.pi (fun _ : Fin N => μ)) H ∧
        ∀ Z∈H, ∃ D : Finset (Fin N), (D.card:ℝ)≤5*logScale N*likelihoodScale N ∧ ∀ g∈G,
          ∑ i∈Dᶜ, W g (Z i) ≤ 1+5*logScale N*((k:ℝ)*logScale N+2*Real.exp (a+3)*(N:ℝ)*M+2) := by
  classical
  obtain ⟨N₀,hsmall⟩ := RepulsiveChaos.polylog_le_rpow (0.05:ℝ) 5 (by norm_num) 1 (by norm_num)
  refine ⟨N₀,?_⟩
  intro N hN hN2 μ _ G hG W hm hW M hM hmean
  obtain ⟨J,hJ,hJL⟩ := ratio_dyadic_count N hN2
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  have hJp : (J:ℝ)≤likelihoodScale N := hJL.trans ((by simpa only [pow_one,logScale] using hsmall N hN : 5*logScale N≤(N:ℝ)^(0.05:ℝ)).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [likelihoodScale,eta])))
  let E := fun j : Fin J => fun g => {z : Phase | ((2:ℝ)^(j.val+1))⁻¹≤W g z}
  let q := fun j : Fin J => (2:ℝ)^(j.val+1)*M
  have hq (j : Fin J) : 0≤q j := by unfold q; positivity
  have hE (j : Fin J) (g : α) : MeasurableSet (E j g) := measurableSet_le measurable_const (hm g)
  have hmass (j : Fin J) (g : α) : μ (E j g)≤ENNReal.ofReal (q j) := by
    let u := ((2:ℝ)^(j.val+1))⁻¹
    have hu : 0<u := by unfold u; positivity
    have he : E j g={z : Phase | ENNReal.ofReal u≤ENNReal.ofReal (W g z)} := by
      ext z
      change u≤W g z ↔ ENNReal.ofReal u≤ENNReal.ofReal (W g z)
      exact (ENNReal.ofReal_le_ofReal_iff (hW g z).1).symm
    rw [he]
    refine (meas_ge_le_lintegral_div ((hm g).ennreal_ofReal.aemeasurable) (ne_of_gt (ENNReal.ofReal_pos.mpr hu)) ENNReal.ofReal_ne_top).trans ?_
    calc
      _ ≤ ENNReal.ofReal M/ENNReal.ofReal u := by gcongr; exact hmean g
      _ = _ := by rw [←ENNReal.ofReal_div_of_pos hu]; congr 1; unfold u q; rw [div_inv_eq_mul]; ring
  have hsel (j : Fin J) := tube_selection g0 μ N hN2 (a+1) (by linarith) k G hG (E j) (q j) (hq j) (hmass j) (fun g _ => hE j g)
  choose H hH hHz using hsel
  let Good := ⋂ j : Fin J,H j
  have hGood : MeasurableSet Good := MeasurableSet.iInter fun j => (hH j).1
  have hprob : (Measure.pi fun _ : Fin N => μ) Goodᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
    unfold Good
    rw [compl_iInter]
    calc
      _ ≤ ∑ j : Fin J, (Measure.pi fun _ : Fin N => μ) (H j)ᶜ := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin J, ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
        sum_le_sum fun j _ => by simpa only [one_mul] using (hH j).2
      _ = ENNReal.ofReal ((J:ℝ)*Real.exp (-(a+1)*likelihoodScale N)) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h := mul_le_mul_of_nonneg_right (hJp.trans (by linarith [Real.add_one_le_exp (likelihoodScale N)] : _≤Real.exp (likelihoodScale N))) (Real.exp_pos (-(a+1)*likelihoodScale N)).le
        rw [←Real.exp_add] at h
        convert h using 1 <;> ring)
  refine ⟨Good,⟨hGood,by simpa only [one_mul] using hprob⟩,?_⟩
  intro Z hZ
  have hz (j : Fin J) : Z∈H j := mem_iInter.mp hZ j
  have hs (j : Fin J) := hHz j Z (hz j)
  choose D hD hcounts using hs
  let Dall := (univ : Finset (Fin J)).biUnion D
  have hDall : (Dall.card:ℝ)≤5*logScale N*likelihoodScale N := by
    calc
      _ ≤ ∑ j : Fin J, ((D j).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _j : Fin J,likelihoodScale N := sum_le_sum fun j _ => hD j
      _ = (J:ℝ)*likelihoodScale N := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hJL hp.le
  refine ⟨Dall,hDall,?_⟩
  intro g hg
  have hcount (j : Fin J) :
      (((Dallᶜ).filter fun i => Z i∈E j g).card:ℝ)≤(k:ℝ)*logScale N+Real.exp (a+3)*(N:ℝ)*q j+2 := by
    have hsub : (Dallᶜ.filter fun i => Z i∈E j g) ⊆ (univ.filter fun i => i∉D j ∧ Z i∈E j g) := by
      intro i hi
      obtain ⟨hnot,hmem⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_compl.mp hnot) (mem_biUnion.mpr ⟨j,mem_univ _,h⟩),hmem⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    convert hcounts j g hg using 1 <;> ring
  have hrem : (N:ℝ)*((2:ℝ)^J)⁻¹≤1 := by
    rw [←div_eq_mul_inv,div_le_one (by positivity)]
    exact (by nlinarith : (N:ℝ)≤(N:ℝ)^2).trans hJ.le
  change ∑ i∈Dallᶜ, W g (Z i)≤_
  calc
    _ ≤ ∑ i∈Dallᶜ, (((2:ℝ)^J)⁻¹+∑ j∈range J, if ((2:ℝ)^(j+1))⁻¹≤W g (Z i) then ((2:ℝ)^j)⁻¹ else 0) :=
      sum_le_sum fun i _ => capped_dyadic_majorant J _ (hW g (Z i)).1 (hW g (Z i)).2
    _ = ((Dallᶜ.card:ℝ)*((2:ℝ)^J)⁻¹)+
      ∑ j : Fin J, ∑ i∈Dallᶜ, if ((2:ℝ)^(j.val+1))⁻¹≤W g (Z i) then ((2:ℝ)^j.val)⁻¹ else 0 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
      congr 1
      rw [←Fin.sum_univ_eq_sum_range]
    _ ≤ 1+∑ j : Fin J, ((k:ℝ)*logScale N+2*Real.exp (a+3)*(N:ℝ)*M+2) := by
      apply add_le_add
      · have hcard : (Dallᶜ.card:ℝ)≤(N:ℝ) := by exact_mod_cast (show Dallᶜ.card≤N from (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
        refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
        simpa using hrem
      · apply sum_le_sum
        intro j _
        have he : (∑ i∈Dallᶜ, if ((2:ℝ)^(j.val+1))⁻¹≤W g (Z i) then ((2:ℝ)^j.val)⁻¹ else 0) =
          ((Dallᶜ.filter fun i => Z i∈E j g).card:ℝ)*((2:ℝ)^j.val)⁻¹ := by
          rw [←sum_filter,sum_const,nsmul_eq_mul]
          rfl
        rw [he]
        have hpow : 1≤(2:ℝ)^j.val := one_le_pow₀ (by norm_num)
        have hpow' : ((2:ℝ)^j.val)⁻¹≤1 := inv_le_one_of_one_le₀ hpow
        refine (mul_le_mul_of_nonneg_right (hcount j) (by positivity)).trans ?_
        unfold q
        rw [add_mul,add_mul,pow_succ]
        have h1 : ((k:ℝ)*logScale N)*((2:ℝ)^j.val)⁻¹≤(k:ℝ)*logScale N := mul_le_of_le_one_right (by positivity) hpow'
        have h2 : Real.exp (a+3)*(N:ℝ)*((2:ℝ)^j.val*2*M)*((2:ℝ)^j.val)⁻¹=2*Real.exp (a+3)*(N:ℝ)*M := by field_simp
        rw [h2]
        linarith
    _ = 1+(J:ℝ)*((k:ℝ)*logScale N+2*Real.exp (a+3)*(N:ℝ)*M+2) := by simp; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hJL (show 0≤(k:ℝ)*logScale N+2*Real.exp (a+3)*(N:ℝ)*M+2 by positivity))
end ChaosF.Proofs
