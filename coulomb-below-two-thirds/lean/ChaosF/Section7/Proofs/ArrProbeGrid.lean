module

public import ChaosF.Section7.Proofs.ArrProbeDirect
public import ChaosF.Section7.Proofs.ArrProbeMesh
public import ChaosF.Section7.Proofs.ArrProbeUnion

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

/-- Joint fine visits over short sets of candidate times, with one offset per pair. -/
theorem arr_probe_grid {F : Pred} {N k : ℕ} (s : ℝ) (Zh : Config N) (M : Fin k → Fin N × Fin N)
    (hM : IsMatching M) (j : Fin k ↪ Fin N) (hj : ∀ e, j e = (M e).1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hsmall : 4 * scTau N + 2 * ((8748 * max 0 (Bs 1) + 364) / gz 1 N +
      6 * Cf * scTau N ^ 2) ≤ 1 / 4)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    {b T' z κ K : ℝ} (hb : s ≤ b) (hT : T' ≤ F.θ) (hz : 0 < z) (hzR : z ≤ scRf N)
    (hκ : 0 < κ) (hK : 0 ≤ K) (w : Fin k → ℝ) (hw : ∀ e, 0 < w e)
    (S : Fin k → Set ℝ) (hS : ∀ e, S e ⊆ Icc b T')
    (hdiam : ∀ e, ∀ t ∈ S e, ∀ u ∈ S e, |t - u| ≤ 100 * scRf N / w e) :
    let y := fun (x : Fin k → Pos) (e : Fin k) (t : ℝ) =>
      (F.dz s (Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0))
        (M e).1 (M e).2 t).1
    volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e,
      (∀ t ∈ Icc b T', ∀ u ∈ Icc b T', ‖y x e t - y x e u‖ ≤ K * w e * |t - u|) ∧
      ∃ t ∈ S e, ‖y x e t‖ ≤ κ * z} ≤
      ENNReal.ofReal ((202 * (4 * (K + κ)) ^ 3 * (z / scRf N) ^ 2) ^ k) := by
  classical
  intro y
  have hmesh (e : Fin k) :
      ∃ G : Finset ℝ, (G.card : ℝ) ≤ 202 * scRf N / z ∧
        (∀ t ∈ G, t ∈ Icc b T') ∧ ∀ t ∈ S e, ∃ u ∈ G, |u - t| ≤ z / w e :=
    arr_probe_time_mesh (hw e) hR hz hzR (S e) (hS e) (hdiam e)
  choose G hcard hG hcover using hmesh
  let r₀ := (K + κ) * z
  let C := (4 * (K + κ)) ^ 3
  let A := fun (t : Fin k → ℝ) =>
    {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e, ‖y x e (t e)‖ ≤ r₀}
  have hr₀ : 0 ≤ r₀ := mul_nonneg (add_nonneg hK hκ.le) hz.le
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hvol (t : Fin k → ℝ) (ht : ∀ e, t e ∈ G e) :
      volume (A t) ≤ ENNReal.ofReal ((C * (z / scRf N) ^ 3) ^ k) := by
    have htimes (e : Fin k) : t e ∈ Icc s F.θ :=
      ⟨hb.trans (hG e (t e) (ht e)).1, (hG e (t e) (ht e)).2.trans hT⟩
    have hrad : (4 * r₀ / scRf N) ^ 3 = C * (z / scRf N) ^ 3 := by
      have he : 4 * r₀ / scRf N = (4 * (K + κ)) * (z / scRf N) := by
        dsimp [r₀]
        ring
      rw [he, mul_pow]
    calc
      _ ≤ ∏ _e : Fin k, ENNReal.ofReal (4 * r₀ / scRf N) ^ 3 :=
        arr_probe_direct s Zh M hM j hj t (fun _ => r₀) P Bs T pad Cf cf h hexp hsmall
          htimes (fun _ => hr₀) hR hτ
      _ = _ := by
        rw [Fin.prod_const, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 4 * r₀ / scRf N),
          hrad, ← ENNReal.ofReal_pow (mul_nonneg hC (pow_nonneg (div_nonneg hz.le hR.le) _))]
  refine arr_probe_union volume hR hz hC G hcard A _ ?_ hvol
  rintro x ⟨hx, hvis⟩
  have hgrid (e : Fin k) : ∃ t ∈ G e, ‖y x e t‖ ≤ r₀ :=
    arr_probe_mesh_cover (hw e) hK (S e) (hS e) (G e) (hG e) (hcover e)
      (y x e) (hvis e).1 (hvis e).2
  choose t ht hhit using hgrid
  exact ⟨t, ht, hx, hhit⟩

end ChaosF.Proofs
