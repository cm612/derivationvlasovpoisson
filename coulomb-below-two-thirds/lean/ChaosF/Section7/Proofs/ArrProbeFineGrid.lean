module

public import ChaosF.Section7.Proofs.ArrProbeGlue
public import ChaosF.Section7.Proofs.ArrProbeGrid
public import ChaosF.Section7.Proofs.ArrProbeDiameter
public import ChaosF.Section7.Proofs.ArrProbeMotion
public import ChaosF.Section6.Proofs.ProbeEvent

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

/-- Joint fine visits over short sets of candidate times, with one offset per pair. -/
theorem arr_probe_fine_grid {F : Pred} {N k : ℕ} (s : ℝ) (Zh : Config N) (M : Fin k → Fin N × Fin N)
    (hM : IsMatching M) (j : Fin k ↪ Fin N) (hj : ∀ e, j e = (M e).1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hsmall : 4 * scTau N + 2 * ((8748 * max 0 (Bs 1) + 364) / gz 1 N +
      6 * Cf * scTau N ^ 2) ≤ 1 / 4)
    {b T' z κ : ℝ} (hb : s ≤ b) (hT : T' ≤ F.θ) (hz : 0 < z) (hzρ : z ≤ scRho N)
    (hzR : z ≤ scRf N) (hκ : 0 < κ) (hκρ : κ * scRho N ≤ scRf N)
    (hd : 2 * Cf * scTau N ≤ scBf N / 8)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2)
    (hr : 16 * scRf N ≤ scBf N)
    (hfast : ∀ e, scBf N / 4 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) :
    let Z := fun x : Fin k → Pos =>
      Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0)
    volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e,
      scBf N / 2 ≤ ‖(F.rel s (Z x) (M e).1 (M e).2 F.α).2‖ ∧
      ∃ t ∈ Icc b T', ‖(F.dz s (Z x) (M e).1 (M e).2 t).1‖ ≤ κ * z} ≤
      ENNReal.ofReal ((202 * (4 * (4 + κ)) ^ 3 * (z / scRf N) ^ 2) ^ k) := by
  intro Z
  let S := fun e => Icc b T' ∩ probeTimeSet (F := F) s Zh (M e).1 (M e).2
  let w := fun e => ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hb₀ : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hw (e : Fin k) : 0 < w e := (by positivity : 0 < scBf N / 4).trans_le (hfast e)
  have hdiam (e : Fin k) (t : ℝ) (ht : t ∈ S e) (u : ℝ) (hu : u ∈ S e) :
      |t-u| ≤ 100 * scRf N / w e :=
    arr_probe_diameter s Zh P Bs T pad Cf cf h _ _ hd (hfast e) t ht.2 u hu.2
  refine le_trans (measure_mono ?_) (arr_probe_grid s Zh M hM j hj P Bs T pad Cf cf h hexp hsmall
    (hz.trans_le hzR) (Real.rpow_pos_of_pos hn _) hb hT hz hzR hκ (by norm_num : (0 : ℝ) ≤ 4)
    w hw S (fun _ _ ht => ht.1) hdiam)
  rintro x ⟨hx,he⟩
  refine ⟨hx,?_⟩
  intro e
  let ξ := glue M 0 (fun d => (x d,0))
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 := probe_glue_unit _ _ _
  have hz' : Z x = shift Zh ξ := arr_probe_glue M hM j hj Zh x hx
  obtain ⟨hf,t,ht,hy⟩ := he e
  rw [hz'] at hf hy
  have hsub := Icc_subset_Icc hb hT
  have hmove := (arr_probe_motion s Zh P Bs T pad Cf cf h hexp hs hr ξ hξ _ _ hf).2
  have hmem := probe_time_support s Zh P Bs T pad Cf cf κ z h hexp hκ.le hzρ hκρ ξ hξ
    (M e).1 (M e).2 (show t ∈ _ from ⟨hsub ht,hy⟩)
  change (∀ t ∈ Icc b T', ∀ u ∈ Icc b T', ‖(F.dz s (Z x) (M e).1 (M e).2 t).1 -
    (F.dz s (Z x) (M e).1 (M e).2 u).1‖ ≤ 4 * w e * |t-u|) ∧ _
  refine ⟨?_,t,⟨ht,hmem⟩,?_⟩
  · rw [hz']
    exact fun t ht u hu => hmove t (hsub ht) u (hsub hu)
  · change ‖(F.dz s (Z x) (M e).1 (M e).2 t).1‖ ≤ κ * z
    rw [hz']
    exact hy

end ChaosF.Proofs
