module
public import ChaosF.Section5.Proofs.LightFarInterpolate
public import ChaosF.Section5.Proofs.LightTimeGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Transfer a fixed-grid event to every slow receiving path and
every instant of its nominal interval. All source labels remain. -/
theorem light_far_slow_rows {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (hε : 0<E.ε N) {h b : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (k : ℕ) (hy : h≤lightFarRadius k)
    (D B : ℝ) (hD : 0<D)
    (hLip : ∀ x x' : Pos,‖x-x'‖≤lightFarRadius k/4→
        ‖lightFarShell χ (E.K N) h k x-lightFarShell χ (E.K N) h k x'‖≤D*‖x-x'‖/(lightFarRadius k)^3)
    (hsmall : (1+logScale N^2+Cf)*lightMesh N≤lightFarRadius k/4)
    (herr : 2*D*(1+logScale N^2+Cf)*lightMesh N/(lightFarRadius k)^3≤B)
    (hmesh : lightMesh N≤h)
    (hbox : logScale N^2+(logScale N^2+Cf)*h≤(N:ℝ)^2)
    (w : Config N) (M : Finset (LightFarKey N)) :
    let y := lightFarRadius k
    let μ := RepulsiveChaos.markLaw E.f b
    let ρ := 3*(2+logScale N^2+Cf)*y
    let A := fun γ : LightFarKey N=>lightFarSlow (N:=N) χ E h b k
      (lightTimeGrid b h (N^10) γ.2) γ.1.val
    (∀ γ,(∀ j∈M,ρ<‖γ.1.val-j.1.val‖)→‖∑ j : Fin N,(A γ (w j)-∫ z,A γ z ∂μ)‖≤B)→
    ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧ Cs.card≤M.card ∧
      ∀ i,‖(w i).1‖≤logScale N^2→‖(w i).2‖≤logScale N^2→
        ¬InBalls ((7+4*logScale N^2+4*Cf)*y) Cs (w i).1→
        ∀ u∈Icc (b-h) b,
          let U := lightFarSlow (N:=N) χ E h b k u (E.φ u b (w i)).1
          ‖∑ j : Fin N,(U (w j)-∫ z,U z ∂μ)‖≤2*B := by
  intro y μ ρ A hgrid
  let Cs := M.image (fun γ=>γ.1.val)
  refine ⟨Cs,?_,card_image_le,?_⟩
  · intro x hx
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hx
    exact light_grid_subset N hN γ.1.property
  intro i hxi hvi hfar u hu U
  let x := (E.φ u b (w i)).1
  have hd := coef_endpoint_displacement hE hh hh1 hb hc (w i) u hu
  have hd' : ‖x-(w i).1‖≤(logScale N^2+Cf)*h :=
    hd.trans ((mul_le_mul_of_nonneg_left (add_le_add hvi (le_refl Cf)) hh.le).trans_eq (by ring))
  have hxb : ‖x‖≤(N:ℝ)^2 := by linarith [norm_sub_norm_le x (w i).1]
  obtain ⟨γ,hγ,herr'⟩ := light_far_slow_interpolate hχ hE hN hε hh hh1 hb hc k hy D hD hLip hsmall u hu x hxb w
  have hγfar (j : LightFarKey N) (hj : j∈M) : ρ<‖γ.1.val-j.1.val‖ := by
    by_contra! hn
    apply hfar
    refine ⟨j.1.val,mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    have heq : (w i).1-j.1.val= - (x-(w i).1)+(x-γ.1.val)+(γ.1.val-j.1.val) := by abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
    rw [norm_neg]
    have he := mul_le_mul_of_nonneg_left hy (show 0≤logScale N^2+Cf by positivity [hE.data.C_pos])
    unfold ρ at hn
    nlinarith only [hd',hγ,hn,hmesh,hy,he]
  have hB := hgrid γ hγfar
  have he : ‖(∑ j : Fin N,(U (w j)-∫ z,U z ∂μ))-
        (∑ j : Fin N,(A γ (w j)-∫ z,A γ z ∂μ))‖≤B := herr'.trans herr
  have heq : (∑ j : Fin N,(U (w j)-∫ z,U z ∂μ))=
      ((∑ j : Fin N,(U (w j)-∫ z,U z ∂μ))-
        (∑ j : Fin N,(A γ (w j)-∫ z,A γ z ∂μ)))+
      (∑ j : Fin N,(A γ (w j)-∫ z,A γ z ∂μ)) := by abel
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith)

end ChaosF.Proofs
