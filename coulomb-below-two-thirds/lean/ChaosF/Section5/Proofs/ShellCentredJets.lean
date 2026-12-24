module
public import ChaosF.Section5.Proofs.ShellRawJets
public import ChaosF.Section5.Proofs.ShellProjectionJets

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos

/-- Chain and product rule for one of the exact centring projections. -/
theorem shell_oneProjection_jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (t : ℝ) (ht : t ∈ Icc (-pad/2) (T+pad/2))
    (K : Pos → Pos) (hKm : Measurable K) (g : X → Phase) (hg : ContDiff ℝ 3 g)
    (R B L : ℝ) (hR : 0≤R) (hB : 0≤B) (hL : 1≤L)
    (hK : ∀ y,‖K y‖≤B) (hSupp : ∀ y,R<‖y‖ → K y=0)
    (s : X) (hgb : ∀ j,1≤j → j≤3 → ‖iteratedFDeriv ℝ j g s‖≤L)
    (n : ℕ) (hn : n≤3) :
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    ContDiff ℝ 3 (fun x=>inner ℝ (score f t (g x)) (forceMean K f t (g x).1)) ∧
    ‖iteratedFDeriv ℝ n (fun x=>inner ℝ (score f t (g x)) (forceMean K f t (g x).1)) s‖≤
      288*C*D*B*sp_C0*R^3*L^6 := by
  let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
  have hD : 0≤D := mul_nonneg hf.C_pos.le (integral_nonneg fun _=>(Real.exp_pos _).le)
  let P := forceMean K f t
  let S := score f t
  have htp : t∈paddedWindow T pad := ⟨by linarith [ht.1,hf.pad_pos],by linarith [ht.2,hf.pad_pos]⟩
  have hSc : ContDiff ℝ 3 S := (outer_score_smooth hf.toRepulsive).comp_contDiff
    (contDiff_const.prodMk contDiff_id) (by intro x; exact ⟨htp,mem_univ _⟩)
  have hSb (j : ℕ) (hj : j≤3) (z : Phase) : ‖iteratedFDeriv ℝ j S z‖≤C :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hf.field_score_derivatives t htp z j hj)
  obtain ⟨hPc,hPb⟩ := shellProjection_jets hf t ht K hKm R B hR hB hK hSupp
  let Lp : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  have hLp : ‖Lp‖≤1 := Lp.opNorm_le_bound zero_le_one fun z=>by simpa [Lp] using norm_fst_le z
  let gx := Lp ∘ g
  have hgxc := Lp.contDiff.comp hg
  have hgxb (j : ℕ) (hj : 1≤j) (hj3 : j≤3) : ‖iteratedFDeriv ℝ j gx s‖≤L := by
    exact (Lp.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast hj3)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hLp).trans (hgb j hj hj3))
  have hSg := hSc.comp hg
  have hPg := hPc.comp hgxc
  have hSgb (j : ℕ) (hj : j≤3) : ‖iteratedFDeriv ℝ j (S ∘ g) s‖≤6*C*L^3 := by
    simpa using shell_chain_bound S g hSc hg 1 1 1 L C (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hL hf.C_pos.le s (by simpa using hSb)
      (fun j h1 h3=>by simpa using hgb j h1 h3) j hj
  let M := D*B*sp_C0*R^3
  have hM : 0≤M := by dsimp [M]; positivity [sp_C0_nonneg]
  have hPgb (j : ℕ) (hj : j≤3) : ‖iteratedFDeriv ℝ j (P ∘ gx) s‖≤6*M*L^3 := by
    simpa using shell_chain_bound P gx hPc hgxc 1 1 1 L M (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hL hM s (by simpa using hPb)
      (fun j h1 h3=>by simpa using hgxb j h1 h3) j hj
  have hprod := shell_inner_derivative_bound (S ∘ g) (P ∘ gx) hSg hPg 1 1 (6*C*L^3) (6*M*L^3)
    (by norm_num) (by norm_num) (by norm_num) (by positivity [hf.C_pos]) (by positivity) s
    (by simpa [norm_iteratedFDeriv_zero] using hSgb 0 (by norm_num)) (fun j _ hj=>hSgb j hj)
    (fun j hj=>by simpa using hPgb j hj) n hn
  refine ⟨?_,?_⟩
  · exact (innerSL ℝ (E:=Pos)).isBoundedBilinearMap.contDiff.comp (hSg.prodMk hPg)
  · exact hprod.trans_eq (by simp only [one_pow,inv_one,mul_one]; dsimp [M]; ring)

end ChaosF.Proofs
