module
public import ChaosF.Section5.Proofs.ShellCentredJets
public import ChaosF.Section5.Proofs.PiecePathJets

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos

/-- A constant added to a `C^3` function changes the `n`-th derivative bound by at most `|c|`. -/
theorem norm_iteratedFDeriv_add_const_le' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {n : ℕ} (hF : ContDiff ℝ 3 F) (hn : n ≤ 3) (c : ℝ) (q : X) :
    ‖iteratedFDeriv ℝ n (fun x => F x + c) q‖ ≤ ‖iteratedFDeriv ℝ n F q‖ + ‖c‖ := by
  have e : (fun x => F x + c) = F + fun _ => c := rfl
  rw [e, iteratedFDeriv_add_apply (hF.of_le (by exact_mod_cast hn)).contDiffAt contDiffAt_const]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  cases n with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ m => simp [iteratedFDeriv_succ_const]

/-- All derivatives of the centred integrand, including both projection
terms and the (constant) mean of the projection. The spatial volume gain is
separated from the visit weight. -/
theorem piece_centred_jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {vel : ℝ → Phase → Pos}
    (hf : ChaosData T pad C c f) (hV : VelData T pad Cs vel) (t : ℝ) (ht : t∈Icc (-pad/2) (T+pad/2))
    (K : Pos → Pos) (hK : ContDiff ℝ 3 K) (hKodd : ∀ x,K (-x) = -K x)
    (g g' : X → Phase) (hg : ContDiff ℝ 3 g) (hg' : ContDiff ℝ 3 g')
    (r v ell L B : ℝ) (hr : 0<r) (hv : 0≤v) (he : 0<ell) (he1 : ell≤1)
    (hvr : v*ell≤r) (hL : 1≤L) (hB : 0≤B)
    (hKb : ∀ j≤3,∀ y,‖iteratedFDeriv ℝ j K y‖≤B*(r^j)⁻¹)
    (hSupp : ∀ y,2*r<‖y‖ → K y=0)
    (q : X) (a b : Phase)
    (hgb : ∀ j,1≤j → j≤3 → ‖iteratedFDeriv ℝ j g q‖≤L ∧ ‖iteratedFDeriv ℝ j g' q‖≤L)
    (hpb : ∀ j,1≤j → j≤3 → ‖iteratedFDeriv ℝ j (fun x=>(g x).1-(g' x).1) q‖≤L*v)
    (hxa : ‖(g q).1-a.1‖≤5*r) (hxb : ‖(g' q).1-b.1‖≤5*r)
    (hva : ‖(g q).2-a.2‖≤3*ell) (hvb : ‖(g' q).2-b.2‖≤3*ell)
    (n : ℕ) (hn : n≤3) :
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    ContDiff ℝ 3 (fun x=>centredS vel f K t (g x) (g' x)) ∧
    ‖iteratedFDeriv ℝ n (fun x=>centredS vel f K t (g x) (g' x)) q‖≤
      576*Cs*B*L^6*(ell^n)⁻¹*
        (if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) +
      5392*Cs*D*B*sp_C0*r^3*L^6*(ell^n)⁻¹ := by
  let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
  have hD : 0≤D := mul_nonneg hf.C_pos.le (integral_nonneg fun _=>(Real.exp_pos _).le)
  have htp : t∈paddedWindow T pad := ⟨by linarith [ht.1,hf.pad_pos],by linarith [ht.2,hf.pad_pos]⟩
  have hCs := hV.C_nonneg htp
  have hK0 (x : Pos) : ‖K x‖≤B := by simpa only [norm_iteratedFDeriv_zero,pow_zero,inv_one,mul_one] using hKb 0 (by norm_num) x
  let S := fun x=>pairS vel K t (g x) (g' x)
  let P := fun x=>projS vel f K t (g x)
  let P' := fun x=>projS vel f K t (g' x)
  have hF : (fun x=>centredS vel f K t (g x) (g' x)) = fun x => (S x - P x - P' x) + projMeanS vel f K t :=
    funext fun x => gen_centred_eq_pieces vel f K hKodd t (g x) (g' x)
  have hSc : ContDiff ℝ 3 S := by
    have hh : ContDiff ℝ 3 (vel t) := hV.slice t htp
    exact (innerSL ℝ (E:=Pos)).isBoundedBilinearMap.contDiff.comp
      (((hh.comp hg).sub (hh.comp hg')).prodMk (hK.comp (hg.fst.sub hg'.fst)))
  obtain ⟨hPc,hPb⟩ := shell_oneProjection_jets hf.toDensData hV t ht K hK.continuous.measurable g hg (2*r) B L
    (by positivity) hB hL hK0 hSupp q (fun j hj h3=>(hgb j hj h3).1) n hn
  obtain ⟨hPc',hPb'⟩ := shell_oneProjection_jets hf.toDensData hV t ht K hK.continuous.measurable g' hg' (2*r) B L
    (by positivity) hB hL hK0 hSupp q (fun j hj h3=>(hgb j hj h3).2) n hn
  have hraw := shell_raw_jets hV htp K hK g g' hg hg' r v ell L B hr hv he he1 hvr hL hB
    hKb hSupp q a b hgb hpb hxa hxb hva hvb n hn
  have hmean := piece_projMean_bound hf hV htp K hK.continuous.measurable r B hr.le hB hK0 hSupp
  have hraw' : ‖iteratedFDeriv ℝ n S q‖ ≤ 576*Cs*B*L^6*(ell^n)⁻¹*
      (if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) := hraw
  have hP1 : ‖iteratedFDeriv ℝ n P q‖≤336*Cs*D*B*sp_C0*(2*r)^3*L^6 := hPb
  have hP2 : ‖iteratedFDeriv ℝ n P' q‖≤336*Cs*D*B*sp_C0*(2*r)^3*L^6 := hPb'
  have hSPc : ContDiff ℝ 3 (fun x => S x - P x - P' x) := (hSc.sub hPc).sub hPc'
  have hle : 1≤(ell^n)⁻¹ := (one_le_inv₀ (pow_pos he n)).mpr (pow_le_one₀ he.le he1)
  have hPnon : 0≤336*Cs*D*B*sp_C0*(2*r)^3*L^6 := by positivity [sp_C0_nonneg]
  have hPbig := mul_le_mul_of_nonneg_left hle hPnon
  have hMnon : 0 ≤ 16*Cs*(B*(D*sp_C0*r^3)) := by positivity [sp_C0_nonneg]
  have hmean' : ‖projMeanS vel f K t‖ ≤ 16*Cs*(B*(D*sp_C0*r^3)) := hmean
  have hMbig := mul_le_mul_of_nonneg_left hle hMnon
  have hFs : ‖iteratedFDeriv ℝ n (fun x => S x - P x - P' x) q‖ ≤
      ‖iteratedFDeriv ℝ n S q‖ + ‖iteratedFDeriv ℝ n P q‖ + ‖iteratedFDeriv ℝ n P' q‖ := by
    have e1 : (fun x => S x - P x - P' x) = (fun x => S x - P x) - P' := rfl
    have e2 : (fun x => S x - P x) = S - P := rfl
    rw [e1, iteratedFDeriv_sub_apply ((hSc.sub hPc).of_le (by exact_mod_cast hn)).contDiffAt
      (hPc'.of_le (by exact_mod_cast hn)).contDiffAt, e2,
      iteratedFDeriv_sub_apply (hSc.of_le (by exact_mod_cast hn)).contDiffAt
      (hPc.of_le (by exact_mod_cast hn)).contDiffAt]
    have h1 := norm_sub_le (iteratedFDeriv ℝ n S q - iteratedFDeriv ℝ n P q) (iteratedFDeriv ℝ n P' q)
    have h2 := norm_sub_le (iteratedFDeriv ℝ n S q) (iteratedFDeriv ℝ n P q)
    linarith
  have hC := norm_iteratedFDeriv_add_const_le' hSPc hn (projMeanS vel f K t) q
  refine ⟨?_,?_⟩
  · rw [hF]
    exact hSPc.add contDiff_const
  · rw [hF]
    refine hC.trans ?_
    change _ ≤ (576*Cs*B*L^6*(ell^n)⁻¹*
        (if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0)) + 5392*Cs*D*B*sp_C0*r^3*L^6*(ell^n)⁻¹
    have e8 : (2*r)^3 = 8*r^3 := by ring
    rw [e8] at hP1 hP2 hPbig
    have hPP : ‖iteratedFDeriv ℝ n P q‖ + ‖iteratedFDeriv ℝ n P' q‖ ≤
        5376*Cs*D*B*sp_C0*r^3*L^6*(ell^n)⁻¹ := by
      linarith [hP1, hP2, hPbig]
    have hL6 : 1 ≤ L^6 := one_le_pow₀ hL
    have hMM : ‖projMeanS vel f K t‖ ≤ 16*Cs*(B*(D*sp_C0*r^3))*L^6*(ell^n)⁻¹ :=
      hmean'.trans ((le_mul_of_one_le_right hMnon hL6).trans
        (le_mul_of_one_le_right (mul_nonneg hMnon (by positivity)) hle))
    linarith [hFs, hraw', hPP, hMM]

end ChaosF.Proofs
