module
public import RepulsiveChaos.Long.Affine.Integrable
public import RepulsiveChaos.Long.Affine.Overlap

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- Exchange of a sum over groups with a sum over their labels. -/
theorem sum_labels_swap {n : ℕ} {K : Type*} (T : Finset K) (L : K → Finset (Fin n))
    (h : K → Fin n → ℝ) :
    ∑ k ∈ T, ∑ i ∈ L k, h k i = ∑ i : Fin n, ∑ k ∈ T.filter (fun k => i ∈ L k), h k i := by
  have hL : ∀ k, ∑ i : Fin n, (if i ∈ L k then h k i else 0) = ∑ i ∈ L k, h k i := by
    intro k
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  calc ∑ k ∈ T, ∑ i ∈ L k, h k i
      = ∑ k ∈ T, ∑ i : Fin n, (if i ∈ L k then h k i else 0) :=
        Finset.sum_congr rfl (fun k _ => (hL k).symm)
    _ = ∑ i : Fin n, ∑ k ∈ T, (if i ∈ L k then h k i else 0) := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ k ∈ T.filter (fun k => i ∈ L k), h k i :=
        Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_filter])

/-- A bounded-overlap sum of set integrals of a nonnegative integrable function. -/
theorem group_sum_bound {K : Type*} {Hs : ℝ} (T : Finset K) (I : K → Set ℝ)
    (hIm : ∀ k, MeasurableSet (I k)) (hIs : ∀ k ∈ T, I k ⊆ Icc 0 Hs) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Icc 0 Hs)) (hg0 : ∀ t ∈ Icc 0 Hs, 0 ≤ g t) (C3 : ℝ)
    (hcount : ∀ t ∈ Icc 0 Hs, ((T.filter (fun k => t ∈ I k)).card : ℝ) ≤ C3) :
    ∑ k ∈ T, ∫ t in I k, g t ≤ C3 * ∫ t in Icc 0 Hs, g t := by
  have hind : ∀ k, IntegrableOn ((I k).indicator g) (Icc 0 Hs) := fun k =>
    hg.indicator (hIm k)
  have hEq : ∀ k ∈ T, ∫ t in I k, g t = ∫ t in Icc 0 Hs, (I k).indicator g t := by
    intro k hk
    rw [setIntegral_indicator (hIm k), inter_eq_right.mpr (hIs k hk)]
  rw [Finset.sum_congr rfl (fun k hk => hEq k hk), ← integral_finsetSum T (fun k _ => hind k)]
  calc ∫ t in Icc 0 Hs, ∑ k ∈ T, (I k).indicator g t
      ≤ ∫ t in Icc 0 Hs, C3 * g t := by
        refine setIntegral_mono_on (integrable_finsetSum T (fun k _ => hind k))
          (hg.const_mul C3) measurableSet_Icc (fun t ht => ?_)
        have hfilt : ∑ k ∈ T, (I k).indicator g t = ∑ k ∈ T.filter (fun k => t ∈ I k), g t := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl (fun k _ => by simp [Set.indicator_apply])
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount t ht) (hg0 t ht)
    _ = C3 * ∫ t in Icc 0 Hs, g t := integral_const_mul _ _

/-- The marked weight is nonnegative on the window when `λ ≥ 0`. -/
theorem markedWeight_nonneg_on {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {H : ℝ} (hH0 : 0 < H) (t : ℝ) (i l : Fin n) :
    0 ≤ markedWeight p a H t i l := by
  have hlam : 0 ≤ p.lam := by
    obtain ⟨-, -, -, -, -, -, -, hl, -, -, -⟩ := ha.valid
    exact hl.le
  unfold markedWeight
  by_cases hil : i = l
  · simp only [hil, ite_true]
    unfold ell
    exact div_nonneg hlam (sq_nonneg _)
  · simp only [hil, ite_false]
    split_ifs
    · have hR : 0 ≤ scaledR a H t i l := by unfold scaledR relR; exact norm_nonneg _
      have hF : 0 ≤ scaledForce p a H t i l := by
        unfold scaledForce
        exact div_nonneg (dimForce_nonneg hlam hR) (sq_nonneg _)
      exact div_nonneg hF hR
    · exact le_refl 0

/-- AC7: the group costs of one scale are dominated by the frame-summed integrand over the
window, with constant `C_χ · C_overlap` from `group_chi_le` and `group_time_overlap`. -/
theorem group_cost_integral (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ tests : FrameTests d,
      (∀ b ∈ tests.frames, ConvexLip (tests.test b)) → ∀ j : ℤ,
      (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * ∑ i ∈ groupLabels p a H s fam K,
          ∫ t in groupInterior p a H s fam K, (metricKinetic p a P H t b (tests.test b) i +
            ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)) ≤
      C * ∫ τ in Icc 0 (H * s), ∑ b ∈ tests.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (tests.test b) i +
          ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b (tests.test b) i l) := by
  obtain ⟨Cc, hCc, Nc, hc⟩ := group_chi_le D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨C3, hC3, N3, hov⟩ := group_time_overlap D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨Cc * C3, mul_pos hCc hC3, max Nc N3, ?_⟩
  intro n d p a hfix hN full P H s rho hd hL fam hfam tests hconv j
  have hNc : Nc ≤ p.N := le_trans (le_max_left _ _) hN
  have hN3 : N3 ≤ p.N := le_trans (le_max_right _ _) hN
  have hL' := hL
  unfold LongData at hL'
  obtain ⟨hsd, -, hspeed, hs, -, -⟩ := hL'
  have hH0 : 0 < H := speedScale_pos hspeed
  have hint_sub : ∀ K ∈ groupKeys p a H s fam, groupInterior p a H s fam K ⊆ Icc 0 (H * s) := by
    intro K hK t ht
    obtain ⟨-, -, -, -, -, hsub⟩ := group_base_bounds p a hsd H s rho hspeed hs fam hfam K hK
    have hL2 : 0 ≤ (logScale p.N) ^ 2 := sq_nonneg _
    have ht' : t ∈ Icc (groupLo p a H s fam K) (groupHi p a H s fam K) := by
      unfold groupInterior at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hsub ht'
  have hf0 : ∀ b ∈ tests.frames, ∀ i : Fin n, ∀ t ∈ Icc 0 (H * s),
      0 ≤ metricKinetic p a P H t b (tests.test b) i +
        ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l := by
    intro b hb i t ht
    have hk := metricKinetic_nn p a P H t b (tests.test b) (hconv b hb) i
    have hm : 0 ≤ ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l :=
      Finset.sum_nonneg (fun l _ => mul_nonneg (markedWeight_nonneg_on hsd hH0 t i l)
        (metricChord_nn p a P H t b (tests.test b) (hconv b hb) i l))
    linarith
  have hchi0 : ∀ b i t, 0 ≤ frameChi a H t b i := by
    intro b i t
    unfold frameChi
    exact velocityWeight_nonneg _
  have hχ0 : ∀ K ∈ groupKeys p a H s fam, ∀ b, 0 ≤ groupChi p a H s fam K b := by
    intro K hK b
    unfold groupChi
    apply Real.sSup_nonneg
    rintro y ⟨t, -, i, -, rfl⟩
    exact hchi0 b i t
  have hg_int : ∀ b ∈ tests.frames, ∀ i : Fin n,
      IntegrableOn (fun τ => frameChi a H τ b i *
        (metricKinetic p a P H τ b (tests.test b) i +
          ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b (tests.test b) i l))
        (Icc 0 (H * s)) := fun b hb i =>
    cost_summand_integrableOn hsd P hspeed hs b (hconv b hb) i
  have hterm : ∀ K ∈ groupKeys p a H s fam, ∀ b ∈ tests.frames, ∀ i ∈ groupLabels p a H s fam K,
      groupChi p a H s fam K b * ∫ t in groupInterior p a H s fam K,
        (metricKinetic p a P H t b (tests.test b) i +
          ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)
      ≤ Cc * ∫ t in groupInterior p a H s fam K, frameChi a H t b i *
        (metricKinetic p a P H t b (tests.test b) i +
          ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l) := by
    intro K hK b hb i hi
    have hI : MeasurableSet (groupInterior p a H s fam K) := by
      unfold groupInterior; exact measurableSet_Icc
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact (ae_restrict_mem hI).mono (fun t ht =>
        mul_nonneg (hχ0 K hK b) (hf0 b hb i t (hint_sub K hK ht)))
    · have hgc : IntegrableOn (fun t => Cc * (frameChi a H t b i *
          (metricKinetic p a P H t b (tests.test b) i +
            ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)))
          (Icc 0 (H * s)) := (hg_int b hb i).const_mul Cc
      exact hgc.mono_set (hint_sub K hK)
    · refine (ae_restrict_mem hI).mono (fun t ht => ?_)
      have h1 : groupChi p a H s fam K b ≤ Cc * frameChi a H t b i :=
        hc p a hfix hNc full H s rho hL fam hfam K hK b i hi t ht
      have h2 := mul_le_mul_of_nonneg_right h1 (hf0 b hb i t (hint_sub K hK ht))
      have h3 : Cc * frameChi a H t b i *
          (metricKinetic p a P H t b (tests.test b) i +
            ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)
          = Cc * (frameChi a H t b i *
            (metricKinetic p a P H t b (tests.test b) i +
              ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)) := by
        ring
      show groupChi p a H s fam K b *
          (metricKinetic p a P H t b (tests.test b) i +
            ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)
        ≤ Cc * (frameChi a H t b i *
            (metricKinetic p a P H t b (tests.test b) i +
              ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l))
      linarith [h2, h3]
  calc (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * ∑ i ∈ groupLabels p a H s fam K,
          ∫ t in groupInterior p a H s fam K, (metricKinetic p a P H t b (tests.test b) i +
            ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l))
      = ∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
          ∑ i ∈ groupLabels p a H s fam K,
            groupChi p a H s fam K b * ∫ t in groupInterior p a H s fam K,
              (metricKinetic p a P H t b (tests.test b) i +
                ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l) :=
        Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum]))
    _ ≤ ∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
          ∑ i ∈ groupLabels p a H s fam K,
            Cc * ∫ t in groupInterior p a H s fam K, frameChi a H t b i *
              (metricKinetic p a P H t b (tests.test b) i +
                ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l) :=
        Finset.sum_le_sum (fun K hK => Finset.sum_le_sum (fun b hb =>
          Finset.sum_le_sum (fun i hi => hterm K (Finset.mem_filter.mp hK).1 b hb i hi)))
    _ = ∑ b ∈ tests.frames, ∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j),
          ∑ i ∈ groupLabels p a H s fam K,
            Cc * ∫ t in groupInterior p a H s fam K, frameChi a H t b i *
              (metricKinetic p a P H t b (tests.test b) i +
                ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l) :=
        Finset.sum_comm
    _ ≤ ∑ b ∈ tests.frames, Cc * ∑ i : Fin n, C3 * ∫ t in Icc 0 (H * s), frameChi a H t b i *
              (metricKinetic p a P H t b (tests.test b) i +
                ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l) := by
        apply Finset.sum_le_sum
        intro b hb
        have e1 : ∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j),
            ∑ i ∈ groupLabels p a H s fam K,
              Cc * ∫ t in groupInterior p a H s fam K, frameChi a H t b i *
                (metricKinetic p a P H t b (tests.test b) i +
                  ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)
          = Cc * ∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j),
              ∑ i ∈ groupLabels p a H s fam K,
                ∫ t in groupInterior p a H s fam K, frameChi a H t b i *
                  (metricKinetic p a P H t b (tests.test b) i +
                    ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun K _ => by rw [Finset.mul_sum])
        rw [e1, sum_labels_swap _ (fun K => groupLabels p a H s fam K) (fun K i =>
          ∫ t in groupInterior p a H s fam K, frameChi a H t b i *
            (metricKinetic p a P H t b (tests.test b) i +
              ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l))]
        apply mul_le_mul_of_nonneg_left _ hCc.le
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine group_sum_bound
          (((groupKeys p a H s fam).filter (fun K => K.scale = j)).filter
            (fun K => i ∈ groupLabels p a H s fam K)) (fun K => groupInterior p a H s fam K)
          (fun K => by unfold groupInterior; exact measurableSet_Icc)
          (fun K hK => hint_sub K (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).1) _ (hg_int b hb i)
          (fun t ht => mul_nonneg (hchi0 b i t) (hf0 b hb i t ht)) C3 (fun t ht => ?_)
        have hfe : (((groupKeys p a H s fam).filter (fun K => K.scale = j)).filter
            (fun K => i ∈ groupLabels p a H s fam K)).filter
            (fun K => t ∈ groupInterior p a H s fam K)
            = (groupKeys p a H s fam).filter (fun K =>
                K.scale = j ∧ i ∈ groupLabels p a H s fam K ∧ t ∈ groupInterior p a H s fam K) := by
          ext K
          simp [Finset.mem_filter, and_assoc]
        have hh := hov p a hfix hN3 full H s rho hL fam hfam j t i
        rw [← hfe] at hh
        exact hh
    _ = Cc * C3 * ∑ b ∈ tests.frames, ∑ i : Fin n, ∫ t in Icc 0 (H * s), frameChi a H t b i *
              (metricKinetic p a P H t b (tests.test b) i +
                ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring))
    _ = Cc * C3 * ∫ τ in Icc 0 (H * s), ∑ b ∈ tests.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (tests.test b) i +
          ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b (tests.test b) i l) := by
        congr 1
        rw [integral_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ => hg_int b hb i))]
        exact Finset.sum_congr rfl (fun b hb => by
          rw [integral_finsetSum _ (fun i _ => hg_int b hb i)])

end RepulsiveChaos
