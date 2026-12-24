module

public import ChaosF.Section3.Proofs.SparseDhigh3
public import ChaosF.Section3.Proofs.SparseDlow2

/-! # Part F, Section 3: the high part, fourth part (cell sums of part (c): integrability and interval identities)

`shPhi` is the cell sum `∑ F |Δv|` over the pairs of the `10V`-neighbourhood (in the slab `[a, a + H]`) with
`V/2 ≤ |Δv|`, the integrand of `st_line1` / `st_line2` (second clause). Its integrability on `[0, t_f]` and the
interval identity `∫_0^{t_f} 1(a ≤ t ≤ T) g = ∫_a^T g` are proved here. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The cell sum of the pairs with `V/2 ≤ |Δv|` in the neighbourhood `near A H a t (10V) q`. -/
noncomputable def shPhi (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H a V : ℝ) (q : Phase)
    (t : ℝ) : ℝ :=
  ∑ i ∈ near A H a t (10 * V) q (γ t),
    ∑ j ∈ (near A H a t (10 * V) q (γ t)).filter (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
      pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖

/-- `∫_0^{t_f} 1(a ≤ t ≤ T) g(t) dt = ∫_a^T g(t) dt` for `0 ≤ a ≤ T ≤ t_f`. -/
lemma sh_ii_int {g : ℝ → ℝ} {tf a T : ℝ} (h0 : 0 ≤ tf) (ha : 0 ≤ a) (haT : a ≤ T) (hTf : T ≤ tf) :
    ∫ t in (0 : ℝ)..tf, (if a ≤ t ∧ t ≤ T then g t else 0) = ∫ t in a..T, g t := by
  have hfun : (fun t => if a ≤ t ∧ t ≤ T then g t else 0) = Set.indicator (Set.Icc a T) g := by
    funext t
    by_cases h : a ≤ t ∧ t ≤ T
    · rw [if_pos h, Set.indicator_of_mem (Set.mem_Icc.2 h)]
    · rw [if_neg h, Set.indicator_of_notMem (fun hm => h (Set.mem_Icc.1 hm))]
  rw [hfun, intervalIntegral.integral_of_le h0, MeasureTheory.setIntegral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le haT]
  refine MeasureTheory.setIntegral_congr_set ?_
  rw [ae_eq_set]
  constructor
  · apply MeasureTheory.measure_mono_null (t := {a})
    · intro x hx
      obtain ⟨⟨_, ⟨h3, h3'⟩⟩, h4⟩ := hx
      exact Set.mem_singleton_iff.2 (le_antisymm (not_lt.1 (fun h => h4 ⟨h, h3'⟩)) h3)
    · exact measure_singleton a
  · have : Set.Ioc a T ⊆ Set.Ioc 0 tf ∩ Set.Icc a T := by
      intro x hx
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨hx.1.le, hx.2⟩⟩
    rw [Set.diff_eq_empty.2 this]
    simp

/-- The cell sum is integrable on `[0, t_f]`. -/
lemma shPhi_int (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {A : Finset (Fin N)} {tf : ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A 0 tf γ f) (H a V : ℝ) (q : Phase)
    (h0 : 0 ≤ tf) :
    IntervalIntegrable (shPhi ζ ε A γ H a V q) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0]
  set Y : ℝ → Fin N → Fin N → ℝ := fun t i j => pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ with hYdef
  set Q : ℝ → Fin N → Fin N → Prop := fun t i j => i < j ∧ i ∈ near A H a t (10 * V) q (γ t) ∧
    j ∈ near A H a t (10 * V) q (γ t) ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖ with hQdef
  have hY : ∀ i ∈ A, ∀ j ∈ A, ContinuousOn (fun t => Y t i j) (Icc 0 tf) := by
    intro i hi j hj
    exact (sci_pairF hζ hε hsys hi hj).mul (((sci_pos hsys hi).2.sub (sci_pos hsys hj).2).norm)
  have hQ : ∀ i ∈ A, ∀ j ∈ A, MeasurableSet (Icc 0 tf ∩ {t | Q t i j}) := by
    intro i hi j hj
    have hC : IsClosed (Icc (0 : ℝ) tf ∩ (fun t => ‖(γ t i).2 - (γ t j).2‖) ⁻¹' Ici (V / 2)) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_Ici
      exact ((sci_pos hsys hi).2.sub (sci_pos hsys hj).2).norm
    by_cases hp : i < j
    · have e : Icc (0 : ℝ) tf ∩ {t | Q t i j} =
          (Icc (0 : ℝ) tf ∩ {t | i ∈ near A H a t (10 * V) q (γ t)}) ∩
            ((Icc (0 : ℝ) tf ∩ {t | j ∈ near A H a t (10 * V) q (γ t)}) ∩
              (Icc (0 : ℝ) tf ∩ (fun t => ‖(γ t i).2 - (γ t j).2‖) ⁻¹' Ici (V / 2))) := by
        ext t
        simp only [mem_inter_iff, mem_setOf_eq, Q, mem_preimage, mem_Ici, hp, true_and]
        tauto
      rw [e]
      exact (sci_meas hsys hi H a (10 * V) q).inter ((sci_meas hsys hj H a (10 * V) q).inter
        hC.measurableSet)
    · have e : Icc (0 : ℝ) tf ∩ {t | Q t i j} = ∅ := by
        ext t; simp [Q, hp]
      rw [e]; exact MeasurableSet.empty
  have hI := sci_ite2 A Y Q hY hQ
  refine hI.congr_fun (fun t _ => ?_) measurableSet_Icc
  have key := sd_conv A (near A H a t (10 * V) q (γ t)) (Finset.filter_subset _ _)
    (fun i j => if V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖ then Y t i j else 0)
  unfold shPhi
  have e1 : (∑ i ∈ A, ∑ j ∈ A, (if Q t i j then Y t i j else 0)) = ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ i ∈ near A H a t (10 * V) q (γ t) ∧ j ∈ near A H a t (10 * V) q (γ t) then
        (if V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖ then Y t i j else 0) else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j ∧ i ∈ near A H a t (10 * V) q (γ t) ∧ j ∈ near A H a t (10 * V) q (γ t) <;>
      by_cases h2 : V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖ <;> simp [hQdef, h1, h2]
  dsimp only
  rw [e1, key]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖ <;> simp [h1, h2, hYdef]

end ChaosF.Proofs
