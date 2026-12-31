module

public import RieszChaos.ProofsB.Mid.MidRawShiftedResidual

@[expose] public section
namespace RieszChaos.ProofsB

/-- Changing the reference field in the shifted residual creates only
linear contractions against the field difference. The primitive,
shift, drift and retained kernel are held fixed. -/
theorem cut_defect_shifted_density {N : ℕ} (α : ℝ) (f g : ℝ → Phase → ℝ) (s : ℝ)
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos) (F : Phase → Phase → ℝ)
    (U R : Phase → Phase → Pos) (Z : Config N) (i j k : Fin N) :
    let a := (N:ℝ)⁻¹
    let ip := ((Z i).1,(Z i).2+a • A (Z i) (Z k))
    let G (z w : Phase) := fderiv ℝ (fun v : Pos => p (z.1,v) w) z.2
    let H (z w : Phase) := fderiv ℝ (fun v : Pos => p z (w.1,v)) w.2
    let A₁ := fderiv ℝ (fun v : Pos => A ((Z i).1,v) (Z k)) (Z i).2
    let A₂ := fderiv ℝ (fun v : Pos => A (Z i) ((Z k).1,v)) (Z k).2
    let δ (l : Fin N) := rieszField α f s (position (Z l)) - rieszField α g s (position (Z l))
    midShiftedResidualDensity α g s p A F U R Z i j k -
        midShiftedResidualDensity α f s p A F U R Z i j k =
      G ip (Z j) (a • (A₁ (δ i) + A₂ (δ k))) +
        (G ip (Z j) - G (Z i) (Z j)) (δ i) +
        (H ip (Z j) - H (Z i) (Z j)) (δ j) := by
  intro a ip G H A₁ A₂ δ
  let Δf (l : Fin N) := rieszAcceleration α Z l - rieszField α f s (position (Z l))
  let Δg (l : Fin N) := rieszAcceleration α Z l - rieszField α g s (position (Z l))
  have hδ (l : Fin N) : δ l = Δg l - Δf l := by
    unfold Δg Δf δ
    abel
  let C := F ip (Z j)-F (Z i) (Z j)-fderiv ℝ (fun x : Pos=>p (x,ip.2) (Z j)) ip.1
    (a • A (Z i) (Z k))
  let L := G ip (Z j) - G (Z i) (Z j)
  let M := H ip (Z j) - H (Z i) (Z j)
  let L' := G ip (Z j)
  change
    (C + a * L' (U (Z i) (Z k) + (A₁ (Δg i) + A₂ (Δg k))) +
      L (Δg i - a • R (Z i) (Z k)) + M (Δg j)) -
    (C + a * L' (U (Z i) (Z k) + (A₁ (Δf i) + A₂ (Δf k))) +
      L (Δf i - a • R (Z i) (Z k)) + M (Δf j)) =
    L' (a • (A₁ (δ i) + A₂ (δ k))) + L (δ i) + M (δ j)
  simp only [hδ,map_add,map_sub,map_smul,smul_eq_mul]
  ring

end RieszChaos.ProofsB
