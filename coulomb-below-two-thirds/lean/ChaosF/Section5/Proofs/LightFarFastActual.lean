module
public import ChaosF.Section5.Proofs.LightFarShells
public import ChaosF.Section5.Proofs.LightFarIncidence
public import ChaosF.Section5.Proofs.LightPathCover

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S5

/-- Fast-source shell field: no probabilistic test of a random
receiving path. The arclength budget is charged only once per fast
source, and the shell cap yields the linear reciprocal count. -/
theorem light_far_fast_actual {χ : ℝ→ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (hε : 0<E.ε N) {h b : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (hmesh : lightMesh N≤h)
    (hbox : logScale N^2+(logScale N^2+Cf)*h+3≤(N:ℝ)^2)
    (k : ℕ) (hy : h≤lightFarRadius k) (hy1 : lightFarRadius k≤1)
    (B : ℝ) (hB : 0<B) (w : Config N) :
    let y := lightFarRadius k
    let F := univ.filter (fun j=>logScale N^2<‖(w j).2‖)
    let A := fun i u j=>charge N • lightFarShell χ (E.K N) h k
      ((E.φ u b (w i)).1-(E.φ u b (w j)).1)
    ∃ M : Finset (Fin N),(M.card:ℝ) ≤
      (Cf+3)*(∑ j∈F,(1+‖(w j).2‖))*(4*charge N/y^2)/B ∧
      (∀ i∈M,‖(w i).1‖≤logScale N^2 ∧ ‖(w i).2‖≤logScale N^2) ∧
      ∀ i,‖(w i).1‖≤logScale N^2→‖(w i).2‖≤logScale N^2→
        (∀ j∈M,2*(logScale N^2+Cf+4)*y<‖(w i).1-(w j).1‖)→
        ∀ u∈Icc (b-h) b,‖∑ j∈F,A i u j‖≤B := by
  intro y F A
  classical
  have hy0 : 0<y := hh.trans_le hy
  have hq : 0<charge N := by unfold charge; positivity
  have hCf := hE.data.C_pos
  let S := univ.filter (fun i : Fin N=>‖(w i).1‖≤logScale N^2 ∧ ‖(w i).2‖≤logScale N^2)
  have hcover (j : Fin N) :
      ∃ Cs : Finset Pos,(Cs : Set Pos)⊆posGrid N ∧
        (Cs.card:ℝ) ≤ ‖(w j).2‖+Cf+2 ∧
        ∀ u∈Icc (b-h) b,‖(E.φ u b (w j)).1‖≤(N:ℝ)^2-h→
          ∃ x∈Cs,‖(E.φ u b (w j)).1-x‖≤h+lightMesh N := by
    exact light_path_cover N hN (fun u=>(E.φ u b (w j)).1) b h (‖(w j).2‖+Cf)
      hh (by positivity) (fun u hu v hv=>light_path_lipschitz hE hh hh1 hb hc (w j) u v hu hv)
  choose C hCgrid hCcard hCcover using hcover
  let r := (logScale N^2+Cf+4)*y
  have hr : 0≤r := by unfold r; positivity
  have hcap (i : Fin N) (hi : i∈S) (u : ℝ) (hu : u∈Icc (b-h) b)
      (j : Fin N) (hj : j∈F) : ‖A i u j‖≤4*charge N/y^2 := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    exact (mul_le_mul_of_nonneg_left
      (light_far_shell_bound hχ hE.cut hε hh k hy _).1 hq.le).trans_eq (by ring)
  have hpath (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈F)
      (he : ∃ u∈Icc (b-h) b,A i u j≠0) : ∃ x∈C j,‖(w i).1-x‖≤r := by
    obtain ⟨u,hu,hne⟩ := he
    obtain ⟨hxi,hvi⟩ := (mem_filter.mp hi).2
    have hnear : ‖(E.φ u b (w i)).1-(E.φ u b (w j)).1‖≤2*y := by
      by_contra! hn
      have he' := (light_far_shell_bound hχ hE.cut hε hh k hy
        ((E.φ u b (w i)).1-(E.φ u b (w j)).1)).2 hn.le
      exact hne (by simp [A,Env.K,he'])
    have hd := coef_endpoint_displacement hE hh hh1 hb hc (w i) u hu
    have hd' := hd.trans (mul_le_mul_of_nonneg_left (add_le_add hvi (le_refl Cf)) hh.le)
    have hpos : ‖(E.φ u b (w j)).1‖≤(N:ℝ)^2-h := by
      have hd1 := norm_sub_norm_le ((E.φ u b (w j)).1) ((E.φ u b (w i)).1)
      rw [norm_sub_rev] at hd1
      linarith [norm_sub_norm_le ((E.φ u b (w i)).1) (w i).1]
    obtain ⟨x,hx,hx'⟩ := hCcover j u hu hpos
    refine ⟨x,hx,?_⟩
    have heq : (w i).1-x= -((E.φ u b (w i)).1-(w i).1)+
        ((E.φ u b (w i)).1-(E.φ u b (w j)).1)+((E.φ u b (w j)).1-x) := by abel
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
    rw [norm_neg]
    have hl := mul_le_mul_of_nonneg_left hy (show 0≤logScale N^2+Cf by positivity)
    unfold r
    linarith only [hd',hnear,hx',hmesh,hy,hl]
  obtain ⟨M,hM,hcard,hrow⟩ := light_fast_row_cover (fun i=>(w i).1) S F C
    (Icc (b-h) b) A r B (4*charge N/y^2) hr hB (by positivity) hcap hpath
  have hCsum : (∑ j∈F,((C j).card:ℝ))≤(Cf+3)*(∑ j∈F,(1+‖(w j).2‖)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    exact (hCcard j).trans (by nlinarith [mul_nonneg hCf.le (norm_nonneg (w j).2),norm_nonneg (w j).2])
  refine ⟨M,hcard.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCsum (by positivity)) hB.le),fun i hi=>(mem_filter.mp (hM hi)).2,?_⟩
  intro i hxi hvi hfar
  exact hrow i (mem_filter.mpr ⟨mem_univ _,hxi,hvi⟩) (by simpa [r,mul_assoc] using hfar)

end ChaosF.Proofs
