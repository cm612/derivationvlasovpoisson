module
public import ChaosF.Section5.Proofs.ShellRawJets
public import ChaosF.Gen.KernelVel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos

/-- Chain and product rule for one of the exact centring projections
`projS s f K t = ⟨s, forceMean⟩ - velMean` (`gen_projS_eq`). -/
theorem shell_oneProjection_jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (t : ℝ) (ht : t ∈ Icc (-pad/2) (T+pad/2))
    (K : Pos → Pos) (hKm : Measurable K) (g : X → Phase) (hg : ContDiff ℝ 3 g)
    (R B L : ℝ) (hR : 0≤R) (hB : 0≤B) (hL : 1≤L)
    (hK : ∀ y,‖K y‖≤B) (hSupp : ∀ y,R<‖y‖ → K y=0)
    (q : X) (hgb : ∀ j,1≤j → j≤3 → ‖iteratedFDeriv ℝ j g q‖≤L)
    (n : ℕ) (hn : n≤3) :
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    ContDiff ℝ 3 (fun x=>projS s f K t (g x)) ∧
    ‖iteratedFDeriv ℝ n (fun x=>projS s f K t (g x)) q‖≤
      336*Cs*D*B*sp_C0*R^3*L^6 := by
  let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
  have hD : 0≤D := mul_nonneg hf.C_pos.le (integral_nonneg fun _=>(Real.exp_pos _).le)
  have hCs : 0≤Cs := hs.C_nonneg (show t ∈ paddedWindow T pad from
    ⟨by linarith [ht.1,hf.pad_pos],by linarith [ht.2,hf.pad_pos]⟩)
  let P := forceMean K f t
  let V := velMean s f K t
  let S := s t
  have htp : t∈paddedWindow T pad := ⟨by linarith [ht.1,hf.pad_pos],by linarith [ht.2,hf.pad_pos]⟩
  have hSc : ContDiff ℝ 3 S := hs.slice t htp
  have hSb (j : ℕ) (hj : j≤3) (z : Phase) : ‖iteratedFDeriv ℝ j S z‖≤Cs :=
    hs.jets t htp z j hj
  obtain ⟨hPc,hPb⟩ := gen_forceMean_jets hf t ht K hKm R B hR hB hK hSupp
  obtain ⟨hVc,hVb⟩ := gen_velMean_jets hf hs htp K hKm R B hR hB hK hSupp
  let Lp : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  have hLp : ‖Lp‖≤1 := Lp.opNorm_le_bound zero_le_one fun z=>by simpa [Lp] using norm_fst_le z
  let gx := Lp ∘ g
  have hgxc := Lp.contDiff.comp hg
  have hgxb (j : ℕ) (hj : 1≤j) (hj3 : j≤3) : ‖iteratedFDeriv ℝ j gx q‖≤L := by
    exact (Lp.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast hj3)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hLp).trans (hgb j hj hj3))
  have hSg := hSc.comp hg
  have hPg := hPc.comp hgxc
  have hVg := hVc.comp hgxc
  have hSgb (j : ℕ) (hj : j≤3) : ‖iteratedFDeriv ℝ j (S ∘ g) q‖≤6*Cs*L^3 := by
    simpa using shell_chain_bound S g hSc hg 1 1 1 L Cs (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hL hCs q (by simpa using hSb)
      (fun j h1 h3=>by simpa using hgb j h1 h3) j hj
  let M := D*B*sp_C0*R^3
  have hM : 0≤M := by dsimp [M]; positivity [sp_C0_nonneg]
  have hM2 : 0≤8*Cs*D*B*sp_C0*R^3 := by positivity [sp_C0_nonneg]
  have hPgb (j : ℕ) (hj : j≤3) : ‖iteratedFDeriv ℝ j (P ∘ gx) q‖≤6*M*L^3 := by
    simpa using shell_chain_bound P gx hPc hgxc 1 1 1 L M (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hL hM q (by simpa using hPb)
      (fun j h1 h3=>by simpa using hgxb j h1 h3) j hj
  have hVgb (j : ℕ) (hj : j≤3) : ‖iteratedFDeriv ℝ j (V ∘ gx) q‖≤6*(8*Cs*D*B*sp_C0*R^3)*L^3 := by
    simpa using shell_chain_bound V gx hVc hgxc 1 1 1 L (8*Cs*D*B*sp_C0*R^3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hL hM2 q (by simpa using hVb)
      (fun j h1 h3=>by simpa using hgxb j h1 h3) j hj
  have hprod := shell_inner_derivative_bound (S ∘ g) (P ∘ gx) hSg hPg 1 1 (6*Cs*L^3) (6*M*L^3)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) q
    (by simpa [norm_iteratedFDeriv_zero] using hSgb 0 (by norm_num)) (fun j _ hj=>hSgb j hj)
    (fun j hj=>by simpa using hPgb j hj) n hn
  have hIn : ContDiff ℝ 3 (fun x => inner ℝ ((S ∘ g) x) ((P ∘ gx) x)) :=
    (innerSL ℝ (E:=Pos)).isBoundedBilinearMap.contDiff.comp (hSg.prodMk hPg)
  have hA : ‖iteratedFDeriv ℝ n (fun x => inner ℝ ((S ∘ g) x) ((P ∘ gx) x)) q‖ ≤ 288*Cs*D*B*sp_C0*R^3*L^6 :=
    hprod.trans_eq (by simp only [one_pow,inv_one,mul_one]; dsimp [M]; ring)
  have hB' : ‖iteratedFDeriv ℝ n (V ∘ gx) q‖ ≤ 48*(Cs*D*B*sp_C0*R^3)*L^6 := by
    have hL3 : L^3 ≤ L^6 := pow_le_pow_right₀ hL (by norm_num)
    have hK0 : 0 ≤ Cs*D*B*sp_C0*R^3 := by positivity [sp_C0_nonneg]
    refine (hVgb n hn).trans ?_
    have e : 6*(8*Cs*D*B*sp_C0*R^3)*L^3 = 48*(Cs*D*B*sp_C0*R^3)*L^3 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hL3 (by positivity)
  have hfn : (fun x=>projS s f K t (g x)) = (fun x => inner ℝ ((S ∘ g) x) ((P ∘ gx) x)) - (V ∘ gx) := by
    funext x
    rw [gen_projS_eq hf hs htp K hKm B hK (g x)]
    rfl
  refine ⟨?_,?_⟩
  · rw [hfn]
    exact hIn.sub hVg
  · rw [hfn]
    change ‖iteratedFDeriv ℝ n ((fun x => inner ℝ ((S ∘ g) x) ((P ∘ gx) x)) - (V ∘ gx)) q‖ ≤ _
    rw [iteratedFDeriv_sub_apply (hIn.of_le (by exact_mod_cast hn)).contDiffAt
      (hVg.of_le (by exact_mod_cast hn)).contDiffAt]
    refine (norm_sub_le _ _).trans ?_
    have hK0 : 0 ≤ Cs*D*B*sp_C0*R^3 := by positivity [sp_C0_nonneg]
    have hL6 : 0 ≤ L^6 := by positivity
    nlinarith [hA, hB', hK0, hL6]

end ChaosF.Proofs
