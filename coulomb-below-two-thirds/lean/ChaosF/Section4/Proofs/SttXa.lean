module

public import ChaosF.Section4.Proofs.SttLd
public import ChaosF.Section4.Proofs.SquareExteriorRow

/-! # `signed_to_triple`, P6 (first part): the exterior displacement `w_ij` and the deterministic rows -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open ChaosF ChaosF.S4

variable {N : ℕ}

/-- The step with the contact radius replaced. -/
def stt_flat (I : Step N) (d : ℝ) : Step N := ⟨I.a, I.b, I.h, d, I.J, I.P⟩

lemma stt_out_far {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε d : ℝ} (hd : 0 < d) {x : Pos} (hx : d/2 ≤ ‖x‖) :
    outForce χ ζ ε d x = coreForce ζ ε x := by
  unfold outForce radialForce
  rw [hχ.outer _ (by rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith), zero_smul, sub_zero]

lemma stt_out_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hε : 0 < E.ε N) (d : ℝ) : Continuous (outForce χ E.ζ (E.ε N) d) := by
  unfold outForce radialForce
  exact (pointwise_core_cont hE.cut hε).sub
    ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε))

/-- For sources outside a contact list the exterior differences do not depend on the cut radius below `d`. -/
lemma stt_miss_flat (I : Step N) (E : Env) (Z : ℝ → Config N) (ht : I.InTime E.T) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    {δ Λ d' : ℝ} {m₁ : ℕ} {S : Finset (Fin N)} (hl : I.IsContactList E Z δ Λ m₁ S) (hd : 0 < I.d) (hd' : 0 < d')
    (hdd : d' ≤ I.d) (back : Bool) (i : Fin N) (hi : i ∈ S) :
    (stt_flat I d').miss E Z (outForce χ E.ζ (E.ε N) d') back S i =
      I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i := by
  unfold Step.miss
  refine sum_congr rfl fun k hk => ?_
  have hkS : k ∉ S := mem_compl.mp (mem_of_mem_erase hk)
  have hki : k ≠ i := ne_of_mem_erase hk
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [show uIcc (stt_flat I d').a (stt_flat I d').b = Icc I.a I.b from uIcc_of_le ht.order] at hu
  have h1 : I.d < ‖(Z u i).1 - (Z u k).1‖ := by
    by_contra h
    refine hkS (hl.list.closed i hi ?_)
    refine mem_filter.mpr ⟨mem_univ _, SimpleGraph.Adj.reachable ?_⟩
    exact ⟨hki.symm, Or.inl ⟨u, hu, not_lt.mp h⟩⟩
  have h2 : I.d/2 < ‖(I.ref E Z back u i).1 - (I.ref E Z back u k).1‖ := by
    by_contra h
    exact hkS (hl.list.closed i hi (hl.visit back i hi k hki ⟨u, hu, not_lt.mp h⟩))
  change charge N * ‖outForce χ E.ζ (E.ε N) d' ((Z u i).1 - (Z u k).1) -
      outForce χ E.ζ (E.ε N) d' ((I.ref E Z back u i).1 - (I.ref E Z back u k).1)‖ = _
  rw [stt_out_far hχ hd' (by linarith), stt_out_far hχ hd' (by linarith),
    stt_out_far hχ hd (by linarith), stt_out_far hχ hd (by linarith)]

/-- The bound `T_i + D_i` of the exterior displacement. -/
noncomputable def stt_extM (I : Step N) (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (back : Bool) (S : Finset (Fin N))
    (s : Fin N → ℝ) (Cs : ℝ) (i : Fin N) : ℝ :=
  Cs * I.h^2 * (∑ k ∈ S, squareKernel (stt_flat I (Step.dFlat N)) E Z back i k * (s i + s k)) +
    I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i

/-- **The exterior displacement**: `|w_ij(t)| ≤ h (T_i + D_i)`. -/
theorem stt_ext_w (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z)
    (ht : I.InTime E.T) (hh : 0 < I.h) (hd : 0 < I.d) (he : 0 < E.ε N) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hf : 0 < Step.dFlat N) (hfd : Step.dFlat N ≤ I.d)
    (Cs : ℝ) (hCs : 0 < Cs)
    (hsec : ∀ x y : Pos, ‖outForce χ E.ζ (E.ε N) (Step.dFlat N) x - outForce χ E.ζ (E.ε N) (Step.dFlat N) y‖ ≤
      Cs * ‖x - y‖ * ((max (Step.dFlat N) ‖x‖^3)⁻¹ + (max (Step.dFlat N) ‖y‖^3)⁻¹))
    {δ Λ : ℝ} {m₁ : ℕ} {S : Finset (Fin N)} (hl : I.IsContactList E Z δ Λ m₁ S) (back : Bool) (s : Fin N → ℝ)
    (hs : ∀ i ∈ S, ∀ t ∈ Icc I.a I.b, ‖I.dev E Z back t i‖ ≤ s i) (i j : Fin N) (hi : i ∈ S) :
    ContinuousOn (stt_Fext E χ Z I back i j) (Icc I.a I.b) ∧
      ∀ t ∈ Icc I.a I.b, ‖stt_duh I back (stt_Fext E χ Z I back i j) t‖ ≤ I.h * stt_extM I E χ Z back S s Cs i := by
  have hphys (k : Fin N) : ContinuousOn (fun u => (Z u k).1) (Icc I.a I.b) := by
    intro u _
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k).hasFDerivAt.comp_hasDerivAt u
      (hZ.2 u)).continuousAt.fst).continuousWithinAt
  have href (k : Fin N) : ContinuousOn (fun u => (I.ref E Z back u k).1) (Icc I.a I.b) :=
    (stt_ref_cont hE Z I ht back k).fst
  have hout := stt_out_cont (N := N) hE hχ he (Step.dFlat N)
  have hpair (k : Fin N) : ContinuousOn (fun u => outForce χ E.ζ (E.ε N) (Step.dFlat N) ((Z u i).1 - (Z u k).1) -
      outForce χ E.ζ (E.ε N) (Step.dFlat N) ((I.ref E Z back u i).1 - (I.ref E Z back u k).1)) (Icc I.a I.b) :=
    (hout.comp_continuousOn ((hphys i).sub (hphys k))).sub (hout.comp_continuousOn ((href i).sub (href k)))
  have hF : ContinuousOn (stt_Fext E χ Z I back i j) (Icc I.a I.b) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact (hpair k).const_smul (charge N)
  refine ⟨hF, fun t htm => ?_⟩
  have hfr := stt_from_mem (E := E) I ht back
  have hFn : IntervalIntegrable (fun v => I.h * ‖stt_Fext E χ Z I back i j v‖) volume I.a I.b :=
    (continuousOn_const.mul hF.norm).intervalIntegrable_of_Icc ht.order
  have hsub : uIcc (I.from' back) t ⊆ Icc I.a I.b := uIcc_subset_Icc hfr htm
  have h1 : ‖stt_duh I back (stt_Fext E χ Z I back i j) t‖ ≤
      |∫ v in (I.from' back)..t, I.h * ‖stt_Fext E χ Z I back i j v‖| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
      have hv' := hsub (uIoc_subset_uIcc hv)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := ht.length
      exact abs_le.2 ⟨by linarith [htm.1, hv'.2], by linarith [htm.2, hv'.1]⟩
    · exact (continuousOn_const.mul (hF.norm.mono hsub)).intervalIntegrable
  have h2 : |∫ v in (I.from' back)..t, I.h * ‖stt_Fext E χ Z I back i j v‖| ≤
      ∫ v in I.a..I.b, I.h * ‖stt_Fext E χ Z I back i j v‖ := by
    have hnn : ∀ v, 0 ≤ I.h * ‖stt_Fext E χ Z I back i j v‖ := fun v => mul_nonneg hh.le (norm_nonneg _)
    have h := intervalIntegral.abs_integral_mono_interval (μ := volume) (c := I.a) (d := I.b) (a := I.from' back) (b := t)
      (f := fun v => I.h * ‖stt_Fext E χ Z I back i j v‖)
      (by
        rw [uIoc_of_le ht.order]
        intro v hv
        have h1 := hsub (uIoc_subset_uIcc hv)
        have h2 : v ∈ Ioc (min (I.from' back) t) (max (I.from' back) t) := hv
        exact ⟨lt_of_le_of_lt (le_min hfr.1 htm.1) h2.1, h1.2⟩)
      (ae_of_all _ hnn) hFn
    rwa [abs_of_nonneg (intervalIntegral.integral_nonneg ht.order fun v _ => hnn v)] at h
  refine (h1.trans h2).trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  have hint (k : Fin N) : IntervalIntegrable (fun u => charge N *
      ‖outForce χ E.ζ (E.ε N) (Step.dFlat N) ((Z u i).1 - (Z u k).1) -
      outForce χ E.ζ (E.ε N) (Step.dFlat N) ((I.ref E Z back u i).1 - (I.ref E Z back u k).1)‖) volume I.a I.b :=
    (continuousOn_const.mul (hpair k).norm).intervalIntegrable_of_Icc ht.order
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have h3 : ∫ v in I.a..I.b, ‖stt_Fext E χ Z I back i j v‖ ≤
      ∑ k ∈ univ.erase i, (stt_flat I (Step.dFlat N)).fdiff E Z (outForce χ E.ζ (E.ε N) (Step.dFlat N)) back i k := by
    have h4 : ∫ v in I.a..I.b, ‖stt_Fext E χ Z I back i j v‖ ≤
        ∫ v in I.a..I.b, ∑ k ∈ univ.erase i, charge N *
          ‖outForce χ E.ζ (E.ε N) (Step.dFlat N) ((Z v i).1 - (Z v k).1) -
          outForce χ E.ζ (E.ε N) (Step.dFlat N) ((I.ref E Z back v i).1 - (I.ref E Z back v k).1)‖ := by
      refine intervalIntegral.integral_mono_on ht.order (hF.norm.intervalIntegrable_of_Icc ht.order)
        ((continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hpair k).norm).intervalIntegrable_of_Icc ht.order)
        fun v _ => ?_
      unfold stt_Fext
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (sum_le_sum fun k _ => ?_)
        (sum_le_sum_of_subset_of_nonneg (erase_subset j (univ.erase i)) fun k _ _ => mul_nonneg hq (norm_nonneg _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    refine h4.trans_eq ?_
    rw [intervalIntegral.integral_finsetSum fun k _ => hint k]
    rfl
  refine h3.trans ?_
  have hrow := square_exterior_row (stt_flat I (Step.dFlat N)) E Z hE hZ ⟨ht.start, ht.order, ht.stop, ht.length⟩ hh hf he χ hχ
    Cs hCs hsec back s S hs i hi
  refine hrow.trans_eq ?_
  unfold stt_extM
  exact congrArg (Cs * I.h^2 * (∑ k ∈ S, squareKernel (stt_flat I (Step.dFlat N)) E Z back i k * (s i + s k)) + ·)
    (stt_miss_flat I E Z ht hχ hl hd hf hfd back i hi)

/-- **The row of `B♭`**, deterministically from the rows at `d` and the small balls. -/
theorem stt_flat_row (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z)
    (ht : I.InTime E.T) (hh : 0 < I.h) (hd : 0 < I.d) {d' : ℝ} (hd' : 0 < d') (hdd : d' ≤ I.d)
    {δ Λ : ℝ} {m₁ : ℕ} {S : Finset (Fin N)} (hΛ : 0 ≤ Λ) (hl : I.IsContactList E Z δ Λ m₁ S) (back : Bool)
    (i : Fin N) (hi : i ∈ S) :
    ∑ j ∈ S, squareKernel (stt_flat I d') E Z back i j ≤ 4 * Λ * (charge N / d'^3) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hphys (k : Fin N) : ContinuousOn (fun u => Z u k) (Icc I.a I.b) := by
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k).hasFDerivAt.comp_hasDerivAt u
      (hZ.2 u)).continuousAt.continuousWithinAt
  have href (k : Fin N) : ContinuousOn (fun u => I.ref E Z back u k) (Icc I.a I.b) := stt_ref_cont hE Z I ht back k
  have hQ : 0 ≤ charge N / d'^3 := div_nonneg hq (by positivity)
  have hpt (W : ℝ → Config N) (u : ℝ)
      (hb : ((S.filter fun k => ‖(W u k).1 - (W u i).1‖ ≤ I.d).card : ℝ) ≤ Λ) :
      ∑ j ∈ S.erase i, squareWeight (stt_flat I d') W i j u ≤
        (∑ j ∈ S.erase i, squareWeight I W i j u) + Λ * (charge N / d'^3) := by
    have h1 : ∀ j ∈ S.erase i, squareWeight (stt_flat I d') W i j u ≤ squareWeight I W i j u +
        (if ‖(W u j).1 - (W u i).1‖ ≤ I.d then charge N / d'^3 else 0) := by
      intro j _
      unfold squareWeight
      change charge N / max d' _ ^ 3 ≤ _
      rw [norm_sub_rev (W u j).1]
      set x := ‖(W u i).1 - (W u j).1‖
      split_ifs with h
      · refine (div_le_div_of_nonneg_left hq (by positivity) (pow_le_pow_left₀ hd'.le (le_max_left _ x) 3)).trans ?_
        exact le_add_of_nonneg_left (div_nonneg hq (by positivity))
      · rw [add_zero, max_eq_right (le_of_lt (lt_of_le_of_lt hdd (not_le.mp h))), max_eq_right (le_of_lt (not_le.mp h))]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hQ
    exact_mod_cast Finset.card_le_card (filter_subset_filter _ (erase_subset _ _))
  have hcont (J : Step N) (hJ : 0 < J.d) (ha : J.a = I.a) (hb : J.b = I.b) (j : Fin N) :
      ContinuousOn (fun u => squareWeight J Z i j u + squareWeight J (I.ref E Z back) i j u) (Icc I.a I.b) := by
    rw [← ha, ← hb]
    exact (square_weight_cont J Z hJ (by rw [ha, hb]; exact hphys) i j).add
      (square_weight_cont J _ hJ (by rw [ha, hb]; exact href) i j)
  have heq (J : Step N) (hJh : J.h = I.h) (ha : J.a = I.a) (hb : J.b = I.b) (hr : J.ref E Z back = I.ref E Z back)
      (hJ : 0 < J.d) : ∑ j ∈ S, squareKernel J E Z back i j =
      (∫ u in I.a..I.b, ∑ j ∈ S.erase i, (squareWeight J Z i j u + squareWeight J (I.ref E Z back) i j u)) / I.h := by
    rw [← sum_erase_add S _ hi, show squareKernel J E Z back i i = 0 by simp [squareKernel], add_zero,
      intervalIntegral.integral_finsetSum fun j _ => (hcont J hJ ha hb j).intervalIntegrable_of_Icc ht.order, sum_div]
    refine sum_congr rfl fun j hj => ?_
    unfold squareKernel
    rw [if_neg (ne_of_mem_erase hj).symm, hr, ha, hb, hJh]
  have hrow := square_kernel_row I E Z hE hZ ht hh hd back S Λ δ m₁ hl i hi
  rw [heq I rfl rfl rfl rfl hd, div_le_iff₀ hh] at hrow
  rw [heq (stt_flat I d') rfl rfl rfl rfl hd', div_le_iff₀ hh]
  have hI1 : IntervalIntegrable (fun u => ∑ j ∈ S.erase i,
      (squareWeight I Z i j u + squareWeight I (I.ref E Z back) i j u)) volume I.a I.b :=
    (continuousOn_finsetSum _ fun j _ => hcont I hd rfl rfl j).intervalIntegrable_of_Icc ht.order
  have hmono : (∫ u in I.a..I.b, ∑ j ∈ S.erase i,
        (squareWeight (stt_flat I d') Z i j u + squareWeight (stt_flat I d') (I.ref E Z back) i j u)) ≤
      ∫ u in I.a..I.b, ((∑ j ∈ S.erase i, (squareWeight I Z i j u + squareWeight I (I.ref E Z back) i j u)) +
        2 * Λ * (charge N / d'^3)) := by
    refine intervalIntegral.integral_mono_on ht.order
      ((continuousOn_finsetSum _ fun j _ => hcont (stt_flat I d') hd' rfl rfl j).intervalIntegrable_of_Icc ht.order)
      (hI1.add intervalIntegrable_const) fun u hu => ?_
    rw [sum_add_distrib, sum_add_distrib]
    have h1 := hpt Z u ((hl.small_ball u hu ((Z u i).1)).1)
    have h2 := hpt (I.ref E Z back) u ((hl.small_ball u hu ((I.ref E Z back u i).1)).2 back)
    linarith
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add hI1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have h3 : 2 * Λ * (charge N / I.d^3) ≤ 2 * Λ * (charge N / d'^3) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hq (by positivity) (pow_le_pow_left₀ hd'.le hdd 3))
      (by positivity)
  have h4 : (I.b - I.a) * (2 * Λ * (charge N / d'^3)) ≤ I.h * (2 * Λ * (charge N / d'^3)) :=
    mul_le_mul_of_nonneg_right ht.length (by positivity)
  have h5 := mul_le_mul_of_nonneg_right h3 hh.le
  calc _ ≤ 2 * Λ * (charge N / d'^3) * I.h + I.h * (2 * Λ * (charge N / d'^3)) := add_le_add (hrow.trans h5) h4
    _ = _ := by ring

end ChaosF.Proofs
