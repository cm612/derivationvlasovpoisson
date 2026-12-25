module
public import ChaosF.Section5.Proofs.ShellChainBounds
public import ChaosF.Section5.Proofs.PiecePointwise
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece
public import RepulsiveChaos.Likelihood.Outer.Regularity

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos
open scoped Topology

/-- The relative velocity field is small on a shell after a co-moving shift, even
when absolute velocities are unbounded. -/
theorem shell_score_shift_bound {T pad Cs : ℝ} {s : ℝ → Phase → Pos}
    (hs : VelData T pad Cs s) {t : ℝ} (ht : t∈paddedWindow T pad)
    (r ell : ℝ) (hr : 0≤r) (he : 0≤ell)
    (a b x y : Phase) (hnear : ‖x.1-y.1‖≤2*r)
    (hvx : ‖x.2-a.2‖≤3*ell) (hvy : ‖y.2-b.2‖≤3*ell) :
    ‖s t x-s t y‖≤6*Cs*(ell+min 1 (r+‖a.2-b.2‖)) := by
  have hC := hs.C_nonneg ht
  have hvel := piece_pair_shift a.2 b.2 x.2 y.2 (3*ell) hvx hvy
  have hscore0 : ‖s t x-s t y‖≤2*Cs :=
    (norm_sub_le _ _).trans (by linarith [hs.norm_le ht x,hs.norm_le ht y])
  have hscore1 : ‖s t x-s t y‖ ≤ Cs*(2*r+‖a.2-b.2‖+6*ell) := by
    apply (hs.lip ht x y).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    apply max_le <;> linarith [norm_nonneg (a.2-b.2),hvel.2]
  rcases le_or_gt (r+‖a.2-b.2‖) 1 with h | h
  · rw [min_eq_right h]
    nlinarith [mul_nonneg hC hr,mul_nonneg hC (norm_nonneg (a.2-b.2))]
  · rw [min_eq_left h.le]
    nlinarith [mul_nonneg hC he]

/-- Uniform bound on the derivative of a pair kernel pulled along two paths.
Only derivatives of the relative position incur the scale loss. -/
theorem shell_raw_jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T pad Cs : ℝ} {s : ℝ → Phase → Pos}
    (hs : VelData T pad Cs s) {t : ℝ} (ht : t∈paddedWindow T pad)
    (K : Pos → Pos) (hK : ContDiff ℝ 3 K)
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
    ‖iteratedFDeriv ℝ n (fun x=>pairS s K t (g x) (g' x)) q‖≤
      576*Cs*B*L^6*(ell^n)⁻¹*
        (if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) := by
  let J := fun x=> (g x).1-(g' x).1
  let S := fun x=>s t (g x)-s t (g' x)
  have hC : 0 ≤ Cs := hs.C_nonneg ht
  have hSsc : ContDiff ℝ 3 (s t) := hs.slice t ht
  have hSb (j : ℕ) (hj : j≤3) (z : Phase) : ‖iteratedFDeriv ℝ j (s t) z‖≤Cs :=
    hs.jets t ht z j hj
  have hgc : ContDiff ℝ 3 (fun x=>s t (g x)) := hSsc.comp hg
  have hg'c : ContDiff ℝ 3 (fun x=>s t (g' x)) := hSsc.comp hg'
  have hSc : ContDiff ℝ 3 S := hgc.sub hg'c
  have hJc : ContDiff ℝ 3 J := hg.fst.sub hg'.fst
  have hKc : ContDiff ℝ 3 (K ∘ J) := hK.comp hJc
  have hSK (j : ℕ) (hj : 1≤j) (hj3 : j≤3) : ‖iteratedFDeriv ℝ j S q‖≤12*Cs*L^3 := by
    have hb1 := shell_chain_bound (s t) g hSsc hg 1 1 1 L Cs
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL hC q
      (by simpa using hSb) (fun j hj hj3=>by simpa using (hgb j hj hj3).1) j hj3
    have hb2 := shell_chain_bound (s t) g' hSsc hg' 1 1 1 L Cs
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL hC q
      (by simpa using hSb) (fun j hj hj3=>by simpa using (hgb j hj hj3).2) j hj3
    have hh := norm_sub_le (iteratedFDeriv ℝ j (fun x=>s t (g x)) q)
      (iteratedFDeriv ℝ j (fun x=>s t (g' x)) q)
    change ‖iteratedFDeriv ℝ j ((fun x=>s t (g x)) - (fun x=>s t (g' x))) q‖≤_
    rw [iteratedFDeriv_sub_apply (hgc.of_le (by exact_mod_cast hj3)).contDiffAt (hg'c.of_le (by exact_mod_cast hj3)).contDiffAt]
    exact hh.trans (by simp only [one_pow,inv_one,mul_one,Function.comp_def] at hb1 hb2; linarith)
  by_cases hnear : ‖J q‖≤2*r
  · have hpos := piece_pair_shift a.1 b.1 (g q).1 (g' q).1 (5*r) hxa hxb
    have hbig : ‖a.1-b.1‖≤12*r := by dsimp [J] at hnear; linarith [hpos.1]
    rw [if_pos hbig]
    let W := ell+min 1 (r+‖a.2-b.2‖)
    have hW : ell≤W := le_add_of_nonneg_right (le_min zero_le_one (by positivity))
    have hS0 := shell_score_shift_bound hs ht r ell hr.le he.le a b (g q) (g' q) hnear hva hvb
    have hS0' : ‖S q‖≤(12*Cs*L^3)*W := by
      refine hS0.trans ?_
      have hLp : 1≤L^3 := one_le_pow₀ hL
      exact mul_le_mul_of_nonneg_right (by nlinarith [hC,mul_le_mul_of_nonneg_left hLp hC]) (he.le.trans hW)
    have hbK (j : ℕ) (hj : j≤3) :
        ‖iteratedFDeriv ℝ j (K ∘ J) q‖≤(6*B*L^3)*(ell^j)⁻¹ :=
      shell_chain_bound K J hK hJc r v ell L B hr hv he he1 hvr hL hB q hKb hpb j hj
    have hprod := shell_inner_derivative_bound S (K ∘ J) hSc hKc ell W (12*Cs*L^3) (6*B*L^3)
      he he1 hW (by positivity) (by positivity) q hS0' hSK hbK n hn
    exact hprod.trans_eq (by dsimp [W]; ring)
  · have hzero : (fun x=>pairS s K t (g x) (g' x)) =ᶠ[𝓝 q] fun _=>0 := by
      have hh : ∀ᶠ x in 𝓝 q,2*r<‖J x‖ :=
        hJc.continuous.norm.continuousAt.eventually (Ioi_mem_nhds (not_le.mp hnear))
      filter_upwards [hh] with x hx
      unfold pairS
      change inner ℝ _ (K (J x))=_
      rw [hSupp _ hx,inner_zero_right]
    rw [(hzero.iteratedFDeriv ℝ n).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ n (fun _ : X=>(0:ℝ)) q=0 := by
      cases n with
      | zero => simp
      | succ n => rw [iteratedFDeriv_succ_const]; rfl
    rw [h0,norm_zero]
    positivity [hC,show 0≤(if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) by split <;> positivity]

end ChaosF.Proofs
