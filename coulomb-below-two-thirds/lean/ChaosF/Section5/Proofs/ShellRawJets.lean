module
public import ChaosF.Section5.Proofs.ShellChainBounds
public import ChaosF.Section5.Proofs.PiecePointwise
public import RepulsiveChaos.Likelihood.Outer.Regularity

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos
open scoped Topology

/-- The relative score is small on a shell after a co-moving shift, even
when absolute velocities are unbounded. -/
theorem shell_score_shift_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t∈paddedWindow T pad)
    (r ell : ℝ) (hr : 0≤r) (he : 0≤ell)
    (a b x y : Phase) (hnear : ‖x.1-y.1‖≤2*r)
    (hvx : ‖x.2-a.2‖≤3*ell) (hvy : ‖y.2-b.2‖≤3*ell) :
    ‖score f t x-score f t y‖≤6*C*(ell+min 1 (r+‖a.2-b.2‖)) := by
  have hC := hf.C_pos.le
  have hvel := piece_pair_shift a.2 b.2 x.2 y.2 (3*ell) hvx hvy
  have hscore0 : ‖score f t x-score f t y‖≤2*C :=
    (norm_sub_le _ _).trans (by linarith [(score_E_bounds hf ht x).1,(score_E_bounds hf ht y).1])
  have hscore1 : ‖score f t x-score f t y‖ ≤ C*(2*r+‖a.2-b.2‖+6*ell) := by
    apply (shell_score_lip hf ht x y).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    apply max_le <;> linarith [norm_nonneg (a.2-b.2),hvel.2]
  rcases le_or_gt (r+‖a.2-b.2‖) 1 with h | h
  · rw [min_eq_right h]
    nlinarith [mul_nonneg hC hr,mul_nonneg hC (norm_nonneg (a.2-b.2))]
  · rw [min_eq_left h.le]
    nlinarith [mul_nonneg hC he]

/-- Uniform bound on the derivative of a score pulled along two paths.
Only derivatives of the relative position incur the scale loss. -/
theorem shell_raw_jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t∈paddedWindow T pad)
    (K : Pos → Pos) (hK : ContDiff ℝ 3 K)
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
    ‖iteratedFDeriv ℝ n (fun x=>pairScore f K t (g x) (g' x)) s‖≤
      576*C*B*L^6*(ell^n)⁻¹*
        (if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) := by
  let J := fun x=> (g x).1-(g' x).1
  let S := fun x=>score f t (g x)-score f t (g' x)
  have hSsc : ContDiff ℝ 3 (score f t) := by
    have hs := outer_score_smooth hf
    have h := hs.comp_contDiff (contDiff_const.prodMk contDiff_id) (by intro x; exact ⟨ht,mem_univ _⟩)
    exact h
  have hSb (j : ℕ) (hj : j≤3) (z : Phase) : ‖iteratedFDeriv ℝ j (score f t) z‖≤C :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hf.field_score_derivatives t ht z j hj)
  have hgc : ContDiff ℝ 3 (fun x=>score f t (g x)) := hSsc.comp hg
  have hg'c : ContDiff ℝ 3 (fun x=>score f t (g' x)) := hSsc.comp hg'
  have hSc : ContDiff ℝ 3 S := hgc.sub hg'c
  have hJc : ContDiff ℝ 3 J := hg.fst.sub hg'.fst
  have hKc : ContDiff ℝ 3 (K ∘ J) := hK.comp hJc
  have hSK (j : ℕ) (hj : 1≤j) (hj3 : j≤3) : ‖iteratedFDeriv ℝ j S s‖≤12*C*L^3 := by
    have hb1 := shell_chain_bound (score f t) g hSsc hg 1 1 1 L C
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL hf.C_pos.le s
      (by simpa using hSb) (fun j hj hj3=>by simpa using (hgb j hj hj3).1) j hj3
    have hb2 := shell_chain_bound (score f t) g' hSsc hg' 1 1 1 L C
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL hf.C_pos.le s
      (by simpa using hSb) (fun j hj hj3=>by simpa using (hgb j hj hj3).2) j hj3
    have hh := norm_sub_le (iteratedFDeriv ℝ j (fun x=>score f t (g x)) s)
      (iteratedFDeriv ℝ j (fun x=>score f t (g' x)) s)
    change ‖iteratedFDeriv ℝ j ((fun x=>score f t (g x)) - (fun x=>score f t (g' x))) s‖≤_
    rw [iteratedFDeriv_sub_apply (hgc.of_le (by exact_mod_cast hj3)).contDiffAt (hg'c.of_le (by exact_mod_cast hj3)).contDiffAt]
    exact hh.trans (by simp only [one_pow,inv_one,mul_one,Function.comp_def] at hb1 hb2; linarith)
  by_cases hnear : ‖J s‖≤2*r
  · have hpos := piece_pair_shift a.1 b.1 (g s).1 (g' s).1 (5*r) hxa hxb
    have hbig : ‖a.1-b.1‖≤12*r := by dsimp [J] at hnear; linarith [hpos.1]
    rw [if_pos hbig]
    let W := ell+min 1 (r+‖a.2-b.2‖)
    have hW : ell≤W := le_add_of_nonneg_right (le_min zero_le_one (by positivity))
    have hS0 := shell_score_shift_bound hf ht r ell hr.le he.le a b (g s) (g' s) hnear hva hvb
    have hS0' : ‖S s‖≤(12*C*L^3)*W := by
      refine hS0.trans ?_
      have hLp : 1≤L^3 := one_le_pow₀ hL
      exact mul_le_mul_of_nonneg_right (by nlinarith [hf.C_pos,mul_le_mul_of_nonneg_left hLp hf.C_pos.le]) (he.le.trans hW)
    have hbK (j : ℕ) (hj : j≤3) :
        ‖iteratedFDeriv ℝ j (K ∘ J) s‖≤(6*B*L^3)*(ell^j)⁻¹ :=
      shell_chain_bound K J hK hJc r v ell L B hr hv he he1 hvr hL hB s hKb hpb j hj
    have hprod := shell_inner_derivative_bound S (K ∘ J) hSc hKc ell W (12*C*L^3) (6*B*L^3)
      he he1 hW (by positivity [hf.C_pos]) (by positivity) s hS0' hSK hbK n hn
    exact hprod.trans_eq (by dsimp [W]; ring)
  · have hzero : (fun x=>pairScore f K t (g x) (g' x)) =ᶠ[𝓝 s] fun _=>0 := by
      have hh : ∀ᶠ x in 𝓝 s,2*r<‖J x‖ :=
        hJc.continuous.norm.continuousAt.eventually (Ioi_mem_nhds (not_le.mp hnear))
      filter_upwards [hh] with x hx
      unfold pairScore
      change inner ℝ _ (K (J x))=_
      rw [hSupp _ hx,inner_zero_right]
    rw [(hzero.iteratedFDeriv ℝ n).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ n (fun _ : X=>(0:ℝ)) s=0 := by
      cases n with
      | zero => simp
      | succ n => rw [iteratedFDeriv_succ_const]; rfl
    rw [h0,norm_zero]
    positivity [hf.C_pos,show 0≤(if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) by split <;> positivity]

end ChaosF.Proofs
