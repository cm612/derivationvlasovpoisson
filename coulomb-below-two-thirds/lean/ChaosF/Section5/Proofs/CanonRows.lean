module
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.CanonWeightedPrimitive

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

theorem canon_rows_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ t ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∀ prim ∈ ({fun K => primitivePS E.s E.f E.φ K N (scTau N) t, fun K z z' => scTau N * primitiveBS E.s E.f E.φ K N (scTau N) t z z'} : Set ((Pos → Pos) → Phase → Phase → ℝ)),
            (∀ i, ∑ j ∈ Dᶜ.erase i, |prim (radialForce χ (midK χ Kt N) (canonR N)) (Z i) (Z j)| ≤ (N : ℝ) ^ (-c) * (scH N / muPlus (scH N) N)) ∧
            (∀ i j, |prim (radialForce χ (midK χ Kt N) (canonR N)) (Z i) (Z j)| ≤ C * (charge N / scRho N)) ∧
            ∀ S' : Finset (Fin N), (S'ᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N → ∀ i,
              |∑ j ∈ S'.erase i, prim (fun x => midK χ Kt N x - radialForce χ (midK χ Kt N) (canonR N) x) (Z i) (Z j)| ≤ (N : ℝ) ^ (-c) * (scH N / muPlus (scH N) N) := by
  obtain ⟨C,hC,m,N₁,hSmall⟩ := canon_small_rows χ hχ Bs T pad Cf cf (a+1) (by linarith)
  refine ⟨C,hC,m,?_⟩
  intro C' m'
  obtain ⟨N₂,hLarge⟩ := canon_large_rows χ hχ Bs T pad Cf cf (a+1) C' (by linarith) m'
  refine ⟨1000*eta,by norm_num [eta],max N₁ N₂,?_⟩
  intro E hE hT N hN h2 Kt hKt t ht
  obtain ⟨Gs,hGs,hSmall'⟩ := hSmall E hE hT N (by omega) h2 Kt hKt.smooth hKt.radial hKt.bounds t ht
  obtain ⟨Gl,hGl,hLarge'⟩ := hLarge E hE hT N (by omega) h2 Kt hKt.smooth hKt.radial hKt.bounds t ht
  let p := likelihoodScale N
  have hp : 1≤p := by unfold p likelihoodScale; exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hτ : 0<scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  refine ⟨Gs∩Gl,⟨hGs.1.inter hGl.1,?_⟩,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hGs.2 hGl.2).trans ?_)
    simp only [one_mul]
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have he : 2≤Real.exp p := by linarith [Real.add_one_le_exp p]
    have heq : Real.exp (-(a+1)*p)*Real.exp p=Real.exp (-a*p) := by rw [← Real.exp_add];congr 1;ring
    exact (by nlinarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(a+1)*p)).le] :
      Real.exp (-(a+1)*p)+Real.exp (-(a+1)*p)≤Real.exp (-(a+1)*p)*Real.exp p).trans_eq heq
  intro Z hZ
  obtain ⟨D,hD,hS⟩ := hSmall' Z hZ.1
  refine ⟨D,hD,?_⟩
  intro prim hprim
  let P := fun K : Pos→Pos=>primitivePS E.s E.f E.φ K N (scTau N) t
  let Q := fun (K : Pos→Pos) z z'=>scTau N*primitiveBS E.s E.f E.φ K N (scTau N) t z z'
  change prim∈({P,Q}:Set ((Pos→Pos)→Phase→Phase→ℝ)) at hprim
  have heq : ∃ b : Bool, ∀ K z z',prim K z z'=charge N*gen_pcI E.s E.f E.φ K t (scTau N) (canonWeight (scTau N) b) z z' := by
    rcases mem_insert_iff.mp hprim with he|he
    · subst prim
      exact ⟨false,fun K z z'=>canon_prim_weight E N t hτ false K z z'⟩
    · have hh := mem_singleton_iff.mp he
      subst prim
      exact ⟨true,fun K z z'=>canon_prim_weight E N t hτ true K z z'⟩
  obtain ⟨b,hb⟩ := heq
  simp_rw [hb]
  simpa only [midK,neg_mul] using (show _ ∧ _ ∧ _ from ⟨(hS b).1,(hS b).2,hLarge' Z hZ.2 b⟩)


end ChaosF.Proofs
