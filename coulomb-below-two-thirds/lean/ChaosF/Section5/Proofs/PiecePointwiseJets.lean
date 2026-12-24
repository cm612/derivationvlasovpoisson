module
public import ChaosF.Section5.Proofs.ShellCentredJets
public import ChaosF.Section5.Proofs.PiecePathJets

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos

/-- All derivatives of the centered integrand, including both projection
terms. The spatial volume gain is separated from the visit weight. -/
theorem piece_centred_jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (t : ℝ) (ht : t∈Icc (-pad/2) (T+pad/2))
    (K : Pos → Pos) (hK : ContDiff ℝ 3 K) (hKodd : ∀ x,K (-x) = -K x)
    (g g' : X → Phase) (hg : ContDiff ℝ 3 g) (hg' : ContDiff ℝ 3 g')
    (r v ell L B : ℝ) (hr : 0<r) (hv : 0≤v) (he : 0<ell) (he1 : ell≤1)
    (hvr : v*ell≤r) (hL : 1≤L) (hB : 0≤B)
    (hKb : ∀ j≤3,∀ y,‖iteratedFDeriv ℝ j K y‖≤B*(r^j)⁻¹)
    (hSupp : ∀ y,2*r<‖y‖ → K y=0)
    (s : X) (a b : Phase)
    (hgb : ∀ j,1≤j → j≤3 → ‖iteratedFDeriv ℝ j g s‖≤L ∧ ‖iteratedFDeriv ℝ j g' s‖≤L)
    (hpb : ∀ j,1≤j → j≤3 → ‖iteratedFDeriv ℝ j (fun x=>(g x).1-(g' x).1) s‖≤L*v)
    (hxa : ‖(g s).1-a.1‖≤5*r) (hxb : ‖(g' s).1-b.1‖≤5*r)
    (hva : ‖(g s).2-a.2‖≤3*ell) (hvb : ‖(g' s).2-b.2‖≤3*ell)
    (n : ℕ) (hn : n≤3) :
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    ContDiff ℝ 3 (fun x=>centredScore f K t (g x) (g' x)) ∧
    ‖iteratedFDeriv ℝ n (fun x=>centredScore f K t (g x) (g' x)) s‖≤
      576*C*B*L^6*(ell^n)⁻¹*
        (if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) +
      4608*C*D*B*sp_C0*r^3*L^6*(ell^n)⁻¹ := by
  let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
  have hD : 0≤D := mul_nonneg hf.C_pos.le (integral_nonneg fun _=>(Real.exp_pos _).le)
  have htp : t∈paddedWindow T pad := ⟨by linarith [ht.1,hf.pad_pos],by linarith [ht.2,hf.pad_pos]⟩
  have hK0 (x : Pos) : ‖K x‖≤B := by simpa only [norm_iteratedFDeriv_zero,pow_zero,inv_one,mul_one] using hKb 0 (by norm_num) x
  let S := fun x=>pairScore f K t (g x) (g' x)
  let P := fun x=>inner ℝ (score f t (g x)) (forceMean K f t (g x).1)
  let P' := fun x=>inner ℝ (score f t (g' x)) (forceMean K f t (g' x).1)
  have heq : (fun x=>centredScore f K t (g x) (g' x)) = S-P-P' := by
    funext x
    exact centred_eq hf.toRepulsive htp K hK.continuous.measurable hKodd B hK0 (g x) (g' x)
  have hSc : ContDiff ℝ 3 S := by
    have hh : ContDiff ℝ 3 (score f t) := (outer_score_smooth hf.toRepulsive).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (by intro x; exact ⟨htp,mem_univ _⟩)
    exact (innerSL ℝ (E:=Pos)).isBoundedBilinearMap.contDiff.comp
      (((hh.comp hg).sub (hh.comp hg')).prodMk (hK.comp (hg.fst.sub hg'.fst)))
  obtain ⟨hPc,hPb⟩ := shell_oneProjection_jets hf t ht K hK.continuous.measurable g hg (2*r) B L
    (by positivity) hB hL hK0 hSupp s (fun j hj h3=>(hgb j hj h3).1) n hn
  obtain ⟨hPc',hPb'⟩ := shell_oneProjection_jets hf t ht K hK.continuous.measurable g' hg' (2*r) B L
    (by positivity) hB hL hK0 hSupp s (fun j hj h3=>(hgb j hj h3).2) n hn
  have hraw := shell_raw_jets hf.toRepulsive htp K hK g g' hg hg' r v ell L B hr hv he he1 hvr hL hB
    hKb hSupp s a b hgb hpb hxa hxb hva hvb n hn
  have hP1 : ‖iteratedFDeriv ℝ n P s‖≤288*C*D*B*sp_C0*(2*r)^3*L^6 := hPb
  have hP2 : ‖iteratedFDeriv ℝ n P' s‖≤288*C*D*B*sp_C0*(2*r)^3*L^6 := hPb'
  have hs1 : ContDiff ℝ 3 (S-P) := hSc.sub hPc
  rw [heq]
  refine ⟨hs1.sub hPc',?_⟩
  rw [iteratedFDeriv_sub_apply (hs1.of_le (by exact_mod_cast hn)).contDiffAt
    (hPc'.of_le (by exact_mod_cast hn)).contDiffAt,
    iteratedFDeriv_sub_apply (hSc.of_le (by exact_mod_cast hn)).contDiffAt
    (hPc.of_le (by exact_mod_cast hn)).contDiffAt]
  have hle : 1≤(ell^n)⁻¹ := (one_le_inv₀ (pow_pos he n)).mpr (pow_le_one₀ he.le he1)
  have hPnon : 0≤288*C*D*B*sp_C0*(2*r)^3*L^6 := by positivity [sp_C0_nonneg,hf.C_pos]
  have hPbig := mul_le_mul_of_nonneg_left hle hPnon
  have h := (norm_sub_le (iteratedFDeriv ℝ n S s-iteratedFDeriv ℝ n P s) (iteratedFDeriv ℝ n P' s)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  exact h.trans (by nlinarith [hraw,hP1,hP2,hPbig])

end ChaosF.Proofs
