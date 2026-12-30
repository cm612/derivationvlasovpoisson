module

public import RieszChaos.ProofsB.InfoGram.ShortSubsequence
public import RieszChaos.ProofsB.Dense.LocalGridConstruction

/-! # A fixed smooth perturbation grid adapted to large short-time observations -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

private theorem short_shift_dependent_extend {E : ℕ → Type*} [∀ j, Zero (E j)]
    (n : ℕ) (p : ∀ j, E (j+n)) : ∃ q : ∀ j, E j, ∀ j, q (j+n) = p j := by
  let q (l : ℕ) : E l := if hl : n≤l then
    cast (congrArg E (Nat.sub_add_cancel hl)) (p (l-n))
    else 0
  refine ⟨q, fun j => ?_⟩
  dsimp only [q]
  rw [dif_pos (by omega : n≤j+n)]
  have hcast (i j : ℕ) (H : i=j) :
      cast (congrArg (fun i=>E (i+n)) H) (p i)=p j := by cases H; rfl
  exact hcast ((j+n)-n) j (Nat.add_sub_cancel_right j n)

private theorem short_tail_membership_shift {E : ℕ → Type*} [∀ j, Zero (E j)]
    (f : ∀ j, E j → CbSmoothProfile) (n : ℕ) (V : Set CbSmoothProfile)
    (hV : ∀ p : ∀ j, E j, (∑' j,f (j+n) (p (j+n))) ∈ V)
    (p : ∀ j, E (j+n)) : (∑' j,f (j+n) (p j)) ∈ V := by
  obtain ⟨q,hq⟩ := short_shift_dependent_extend n p
  have he : (∑' j, f (j+n) (q (j+n))) = ∑' j, f (j+n) (p j) :=
    tsum_congr fun j => congrArg (f (j+n)) (hq j)
  rw [← he]
  exact hV q

set_option maxHeartbeats 1200000 in
theorem fixed_short_supported_grid {A R T : ℝ}
    {u : CbSmoothProfile} {V : Set CbSmoothProfile}
    (hu : u∈profileOA A) (hV : IsOpen V) (h0 : (0:CbSmoothProfile)∈V)
    (t : ℕ→ℝ) (ht : IsShortTimeNullSequence t) (hU : ShortScaleUnbounded t)
    (hT : 0<T) (hT₁ : T≤1) :
    ∃ G : DenseLocalGridConstruction A R u V id (fun N=>(t N)⁻¹) 31,
      ∀ j,t (G.s j)∈fixedTimeInterval T ∧
        ((Real.log (G.m j:ℝ))^2)⁻¹≤t (G.s j) ∧
        ((j:ℝ)+1)^2≤t (G.s j)*Real.log (G.m j:ℝ) := by
  obtain ⟨W,hW,hz,hsub,hstay⟩ := exists_open_perturbation_neighbourhood hu hV h0
  obtain ⟨s,b,hs,hb,H⟩ := infoGram_short_block_subsequence t ht hU (1/10000) 31 T
    (by norm_num) le_rfl (by norm_num) hT
  let m (j : ℕ) := (2^(b j):ℕ)
  let a (j : ℕ) := (m j:ℝ)^(-(31+(j:ℝ)+1))
  have hm (j : ℕ) : 2≤m j := by
    have hlog : 0<Real.log (m j:ℝ) := by
      have h := (H j).2.2.2.2.2
      have hp : 0<((j:ℝ)+1)^2 := by positivity
      exact pos_of_mul_pos_right (hp.trans_le h) (ht.positive _).le
    have hmp : 1<(m j:ℝ) := (Real.log_pos_iff (Nat.cast_nonneg _)).mp hlog
    exact (show 1<m j by exact_mod_cast hmp)
  have ha j : 0<a j := by
    have hMp : 0<(m j:ℝ) := by exact_mod_cast (show 0<m j from zero_lt_two.trans_le (hm j))
    unfold a
    positivity
  have hSmall (j : ℕ) : a j ≤ (m j:ℝ)^(-(31+(j:ℝ))) := by
    unfold a
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤m j by have := hm j; omega)) (by linarith)
  obtain ⟨n,hn⟩ := (dense_grid_series_small_tail R m hm a (fun j=>(ha j).le)
    (by norm_num : (0:ℝ)≤31) hSmall hW hz).exists
  let m' (j : ℕ) := m (j+n)
  let a' (j : ℕ) := a (j+n)
  let s' (j : ℕ) := s (j+n)
  have hm' j : 2≤m' j := hm (j+n)
  have ha' j : 0<a' j := ha (j+n)
  have hSm' j : a' j≤(m' j:ℝ)^(-(31+(j:ℝ)+1)) := by
    unfold a' a m'
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤m' j by have := hm' j; omega))
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have haSer j : a' j≤(m' j:ℝ)^(-(31+(j:ℝ))) := (hSm' j).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤m' j by have := hm' j; omega)) (by linarith))
  let P := denseGridSeries R m' hm' a'
  have hP (p : DenseGridParams R m') : P p∈W := by
    let E (j : ℕ) := ParameterSpace (Fintype.card {x // x∈tbCentres R (m j)})
    let f (j : ℕ) (v : E j) := denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) v
    have hn' : ∀ q : ∀ j,E j,(∑' j,f (j+n) (q (j+n)))∈W := hn
    change (∑' j,f (j+n) (p j))∈W
    exact short_tail_membership_shift f n W hn' p
  have hScale (j : ℕ) : ((j:ℝ)+1)^2≤t (s' j)*Real.log (m' j:ℝ) := by
    have hp : (j:ℝ)+1 ≤ ((j+n:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (pow_le_pow_left₀ (by positivity) hp 2).trans (H (j+n)).2.2.2.2.2
  have hMesh (j : ℕ) : (m' j:ℝ) ≤ (s' j:ℝ)^((1:ℝ)/10000) ∧
      (s' j:ℝ)^(-(1:ℝ)/100) ≤ a' j ∧ Real.log (m' j:ℝ)≤denseRN id (s' j)/6 ∧
      ((j:ℝ)+1)^2*(t (s' j))⁻¹≤Real.log (m' j:ℝ) := by
    obtain ⟨hN,htime,hMesh,hWidth,_,_⟩ := H (j+n)
    have ht0 := ht.positive (s' j)
    refine ⟨hMesh,hWidth,?_,?_⟩
    · have hM : 0<(m' j:ℝ) := by exact_mod_cast (show 0<m' j by have := hm' j; omega)
      have hN' : 0<(s' j:ℝ) := by exact_mod_cast (show 0<s' j from zero_lt_two.trans_le hN)
      have hh := Real.log_le_log hM hMesh
      rw [Real.log_rpow hN'] at hh
      simp only [denseRN,id_eq,sub_self,max_eq_left zero_le_one,div_one]
      linarith [Real.log_nonneg (by exact_mod_cast (show 1≤s' j from (by norm_num : 1≤2).trans hN) : 1≤(s' j:ℝ))]
    · rw [←div_eq_mul_inv,div_le_iff₀ ht0]
      simpa only [mul_comm] using hScale j
  let G : DenseLocalGridConstruction A R u V id (fun N=>(t N)⁻¹) 31 :=
    ⟨W,hW,hz,hsub,hstay,s',hs.comp (strictMono_nat_of_lt_succ (by intro j; omega)),
      m',hm',a',ha',hSm',P,rfl,
      dense_grid_series_continuous R m' hm' a' (fun j=>(ha' j).le) (by norm_num) haSer,
      hP,fun j=>⟨(H (j+n)).1,le_rfl,(one_le_inv₀ (ht.positive _)).mpr
        ((H (j+n)).2.1.2.trans hT₁)⟩,hMesh⟩
  exact ⟨G,fun j=>⟨(H (j+n)).2.1,(H (j+n)).2.2.2.2.1,hScale j⟩⟩

end RieszChaos.ProofsB
