module

public import ChaosF.Section9.Proofs.LngBPair
public import ChaosF.Section9.Proofs.LngBStrongScale
public import ChaosF.Section9.Proofs.LngBAttain

/-! # Strong secondary groups on the long block (L10020–10082)

The short horizon allows the absolute exterior estimate with zero common
acceleration. The input is the projected virial estimate of Section 3.
-/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

def lngB_virial (C : ℝ) : Prop := ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ {ε : ℝ}, 0 < ε →
    ∀ {N : ℕ}, 1 ≤ N → ∀ (A : Finset (Fin N)) (k : ℕ), 1 ≤ k → (A.card : ℝ) ≤ k →
    ∀ {t : ℝ}, 0 ≤ t → ∀ (γ : ℝ → Config N) (e : ℝ → Fin N → Pos),
      Sparse.IsSystem ζ ε A 0 t γ e → ∀ (g : ℝ → Pos), ContinuousOn g (Icc 0 t) →
      (∫ u in (0:ℝ)..t, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), Sparse.pairF ζ ε (γ u) i j) ≤
        C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
          k * ∫ u in (0:ℝ)..t, ∑ i ∈ A, ‖e u i - g u‖)

lemma lngB_virial_tot {C : ℝ} (hC : 0 < C) (hv : lngB_virial C)
    {P : Pm} (hp : 0 < P.C) {N : ℕ} (hN : 2 ≤ N)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hr : Ready P D T pad Cf cf f)
    (H : Entries N) (hh : IsHistory D H) (j : Fin N) (hj : j ∉ D.O)
    {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H j) :
    let k := (P.m₀ : ℝ) + 1
    tot D H t j ≤ sc xD N + k * (C * (k ^ 3 * Real.sqrt (charge N / D.ε) +
      k * (k * (sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)))))) := by
  let k := (P.m₀ : ℝ) + 1
  let E := sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ))
  let B := C * (k ^ 3 * Real.sqrt (charge N / D.ε) + k * (k * E))
  have hD := hr.physical
  have hcard : ((grp D j).card : ℝ) ≤ ((P.m₀ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ_of_le (hr.launch.size j hj)
  have hc : ((grp D j).card : ℝ) ≤ k := by simpa [k] using hcard
  have hE : 0 ≤ E := by
    have hlog := st_logScale_one hN
    have ht0 := ht.1
    unfold E Pm.Lc sc
    positivity
  have hB : 0 ≤ B := by unfold B k; positivity
  have hsys := lngB_subsystem hN D hD (grp D j) ht
  have hsum := hv D.ζ hD.cut (block_eps_pos D hN) (N := N) (by omega)
    (grp D j) (P.m₀ + 1) (by omega) hcard ht.1 D.γ _ hsys (fun _ => 0) continuousOn_const
  simp only [sub_zero, Nat.cast_add, Nat.cast_one] at hsum
  have hext := (lngB_group_exterior hN D hD P hr.force H hh j ht he).trans
    (mul_le_mul_of_nonneg_right hc hE)
  refine le_trans (lngB_group_charge hN D hD H hh j ht he hB ?_)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hB))
  intro i hi _
  obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
  refine (lngB_pair_impulse hN D hD _ ht (lngA_grp_self D j) hi' hne.symm).trans
    (hsum.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hext (by unfold k; positivity : 0 ≤ k))) hC.le

theorem lngB_strong (hvir : ∃ C : ℝ, 0 < C ∧ lngB_virial C)
    (P : Pm) (hp : 0 < P.C) (Cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ {T pad cf : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N), Ready P D T pad Cf cf f → D.tf < pad → ∀ H, IsHistory D H →
      ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ sc xf N := by
  obtain ⟨C,hC,hv⟩ := hvir
  obtain ⟨Na,ha⟩ := lngB_strong_scale P hp C hC
  obtain ⟨Nb,hb⟩ := lngB_force_scale P hp Cf hCf
  refine ⟨max Na Nb, ?_⟩
  intro N hlarge hN T pad cf f D hr hpad H hh u hu j he
  have hD := hr.physical
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hf : 0 < sc xf N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _
  by_cases hj : j ∈ D.O
  · have h0 : u = 0 := le_antisymm (by simpa [entry, hj] using he) hu.1
    rw [h0, lngB_bar_zero D hD hpad j, sub_self, norm_zero]
    exact hf.le
  have hat : u ≤ att D H (2/3 * sc xf N) j := by
    apply le_csInf
    · exact ⟨D.tf + 1, Or.inl rfl⟩
    rintro w (hw | ⟨hw, hw'⟩)
    · rw [mem_singleton_iff.mp hw]; linarith [hu.2]
    by_contra! hwv
    have htot := (lngB_virial_tot hC hv hp hN D hr H hh j hj hw (hwv.le.trans he)).trans
      (ha N (by omega) hN D.β hD.beta w ⟨hw.1, hw.2.trans hD.range.2⟩)
    linarith
  let V := fun v => ‖(D.γ v j).2 - (D.bar v j).2‖
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  have hcont : ContinuousOn V (Icc 0 u) := by
    have hbar : ContinuousOn (fun v => (D.bar v j).2) (Icc 0 D.tf) :=
      fun v hv' => ((lngB_bar_deriv D hD hpad j hv').continuousAt.continuousWithinAt).snd
    exact ((lngA_phys_vel D hD j).sub hbar).norm.mono hsub
  obtain ⟨v, hvm, hvmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.1) hcont
  have hvD := hsub hvm
  have hmax : 0 ≤ V v := norm_nonneg _
  have herr := lngB_error hN hr.data D hD hpad H hh P hr.force j hvD (hvm.2.trans he)
    (by positivity : 0 ≤ 2/3 * sc xf N) (hvm.2.trans hat) hmax
    (fun w hw => hvmax (show w ∈ Icc 0 u from ⟨hw.1,hw.2.trans hvm.2⟩))
  obtain ⟨hfar,hcoef⟩ := hb N (by omega) hN v ⟨hvm.1, hvD.2.trans hD.range.2⟩
  have hfield := mul_le_mul_of_nonneg_right hcoef hmax
  have hae : sc xe N ≤ sc xf N :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xe, xf, eta])
  refine (show V u ≤ V v from hvmax (show u ∈ Icc 0 u from ⟨hu.1, le_rfl⟩)).trans ?_
  unfold V at *
  linarith

end ChaosF.Proofs
