module

public import ChaosF.Section7.Proofs.ArrProbeMotion
public import ChaosF.Section7.Proofs.ArrProbeTuple
public import ChaosF.Section7.Proofs.ArrProbeFineMeas
public import ChaosF.Section7.Proofs.ArrProbeCoarseMeas

/-! # Enlarging fine visits to the tuple event in the coarse mean -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 MeasureTheory

def arr_probe_coarse (N : ℕ) {n : ℕ} (F : Pred) (s b T' : ℝ)
    (Q' : (Fin (n + 2) → Phase) → Prop) : Set (Fin (n + 2) → Phase) :=
  {w | Q' w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ∧
    ∃ t ∈ Icc F.α F.θ, b - scRf N / scBf N ≤ t ∧ t ≤ T' + scRf N / scBf N ∧
      ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N}

def arr_probe_fine {N : ℕ} (F : Pred) (s b T' κ z : ℝ) (i j : Fin N) : Set (Config N) :=
  {Y | scBf N / 2 ≤ ‖(F.rel s Y i j F.α).2‖ ∧ ∃ t ∈ Icc b T', ‖(F.dz s Y i j t).1‖ ≤ κ*z}

theorem arr_probe_reverse {N : ℕ} (F : Pred) (s b T' κ z : ℝ) (i j : Fin N) :
    arr_probe_fine F s b T' κ z i j ⊆ arr_probe_fine F s b T' κ z j i := by
  rintro Y ⟨hv, t, ht, hx⟩
  refine ⟨?_, t, ht, ?_⟩
  · simpa only [Pred.rel, Prod.snd_sub, norm_sub_rev (F.path s Y i F.α).2] using hv
  · simpa only [Pred.dz, Prod.fst_sub, norm_sub_rev (F.pred s Y i j t).1] using hx

theorem arr_probe_shift_fine {F : Pred} {N n : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2)
    (hr : 16 * scRf N ≤ scBf N)
    {b T' z κ : ℝ} (hb : s ≤ b) (hT : T' ≤ F.θ) (hzρ : z ≤ scRho N)
    (hκ : 0 < κ) (hκρ : κ * scRho N ≤ scRf N)
    (Y : Config N) (S : Finset (Fin N)) (ξ : Fin N → Pos) (hξ : ∀ i ∈ S, ‖ξ i‖ ≤ 1)
    (m : Fin (n + 2) → Fin N) (hf : Y ∈ arr_probe_fine F s b T' κ z (m 0) (m 1))
    (Q' : (Fin (n + 2) → Phase) → Prop)
    (hq : Q' fun r => (Y + arrShift S (scRf N) ξ) (m r)) :
    (fun r => (Y + arrShift S (scRf N) ξ) (m r)) ∈ arr_probe_coarse N F s b T' Q' := by
  let Z := Y + arrShift S (scRf N) ξ
  let x := fun i => if i ∈ S then ξ i else 0
  have hx : ∀ i, ‖x i‖ ≤ 1 := by
    intro i
    by_cases hi : i ∈ S
    · simpa [x, hi] using hξ i hi
    · simp [x, hi]
  have hu : shift Z x = Y := arr_probe_shift_undo S Y ξ
  obtain ⟨hv,t,ht,hd⟩ := hf
  have ht' : t ∈ Icc s F.θ := Icc_subset_Icc hb hT ht
  have hv' := (arr_probe_motion s Z P Bs T pad Cf cf h hexp hs hr x hx (m 0) (m 1)
    (by rw [hu]; exact hv)).1
  have hco := probe_time_support s Z P Bs T pad Cf cf κ z h hexp hκ.le hzρ hκρ x hx
    (m 0) (m 1) (show t ∈ _ from ⟨ht', by rw [hu]; exact hd⟩)
  have hR : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg := div_nonneg hR hB
  refine ⟨hq, hv', t, ⟨h.mem.1.trans ht'.1,ht'.2⟩, (sub_le_self _ hg).trans ht.1,
    ht.2.trans (le_add_of_nonneg_right hg), hco.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) hR

end ChaosF.Proofs
