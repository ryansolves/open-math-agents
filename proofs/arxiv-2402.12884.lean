import OMAStatements.S_arxiv_2402_12884

-- Credit: @ryansolves
-- Conjecture 9 with its optimal constant, including the one-edge equality case.

namespace SharpRandic

/-- The optimal coefficient follows by combining the matching and
nonmatching contributions. Here v²=(m−k)/2. -/
theorem sharp_scalar (k : ℕ) (m R a b v : ℝ)
    (hm : 0 < m) (hv : 0 ≤ v) (hR : 0 ≤ R) (total : R = a+b)
    (rest : m = k+2*v^2) (matching : (k:ℝ)^2 ≤ m*a)
    (coarse : 2*(m-k) ≤ (m+1)*b) (fine : 2*v^3 ≤ m*b) :
    (k:ℝ)^(2/3 : ℝ) ≤ R := by
  have product : 0 < m*(m+1) := by positivity
  have small : (k:ℝ)^2*(m+1)+2*m*(m-k) ≤ (m*(m+1))*R := by
    rw [total]
    nlinarith only [mul_le_mul_of_nonneg_right matching (show 0 ≤ m+1 by linarith),
      mul_le_mul_of_nonneg_left coarse hm.le]
  rcases k with _|k
  · simpa using hR
  rcases k with _|k
  · norm_num at small ⊢
    apply le_of_mul_le_mul_left (a := m*(m+1)) _ product
    nlinarith only [small,sq_nonneg (m-1)]
  rcases k with _|k
  · norm_num at small ⊢
    have bound : (8/5 : ℝ) ≤ R := by
      apply le_of_mul_le_mul_left (a := m*(m+1)) _ product
      nlinarith only [small,sq_nonneg (m-2)]
    apply le_trans _ bound
    have cube : ((2:ℝ)^(2/3 : ℝ))^3 = 4 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra! h
    have := pow_lt_pow_left₀ h (by norm_num) (by decide : 3 ≠ 0)
    linarith
  let K := (↑(k+3) : ℝ)
  let u := K^(1/3 : ℝ)
  have kthree : 3 ≤ K := by dsimp [K]; exact_mod_cast (show 3 ≤ k+3 by omega)
  have kp : 0 ≤ K := by linarith
  have up : 0 ≤ u := Real.rpow_nonneg kp _
  have cube : u^3 = K := by
    dsimp [u]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul kp]
    norm_num
  have u2 : u^2 = K^(2/3:ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul kp]
    norm_num
  change K^(2/3 : ℝ) ≤ R
  rw [← u2]
  have umin : 27/19 ≤ u := by
    by_contra! h
    have hc := pow_lt_pow_left₀ h up (by decide : 3 ≠ 0)
    linarith
  have hcore : m*u^2 ≤ K^2 + 2*v^3 := by
    change m = K + 2*v^2 at rest
    rw [rest, ← cube]
    have nonneg := mul_nonneg (pow_nonneg up 5) (show 0 ≤ 19*u/27-1 by linarith)
    have sq := mul_nonneg (sq_nonneg (v-2*u^2/3)) (show 0 ≤ v+u^2/3 by positivity)
    nlinarith only [nonneg,sq]
  apply le_of_mul_le_mul_left (a:=m) _ hm
  change K^2 ≤ m*a at matching
  rw [total]
  linarith only [matching,fine,hcore, mul_add m a b]

end SharpRandic

namespace SharpRandic
open OMA.S_arxiv_2402_12884

theorem matching_even {n} (G : SimpleGraph (Fin n)) {M : Finset (Fin n × Fin n)}
    (h : isMatching G M) : M.card = 2*(M.card/2) := by
  classical
  let L := M.filter fun e => e.1 < e.2
  let R := M.filter fun e => ¬ e.1 < e.2
  have ne (e) (he : e ∈ M) : e.1 ≠ e.2 := by
    have adj : G.Adj e.1 e.2 := by simpa [darts] using h.1 he
    exact adj.ne
  have flip : L.image Prod.swap = R := by
    ext e
    simp only [L,R,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨f,⟨hf,order⟩,rfl⟩
      exact ⟨h.2.1 _ hf,not_lt_of_gt order⟩
    · rintro ⟨he,order⟩
      exact ⟨e.swap,⟨h.2.1 e he,lt_of_le_of_ne (le_of_not_gt order) (ne e he).symm⟩,Prod.swap_swap e⟩
  have same : L.card = R.card := by rw [← flip,Finset.card_image_of_injective _ Prod.swap_injective]
  have sum : L.card+R.card = M.card := Finset.card_filter_add_card_filter_not ..
  omega

theorem endpoint_degrees {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v} (adj : G.Adj u v) : G.degree u + G.degree v ≤ G.edgeFinset.card+1 := by
  classical
  have common : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u,v)} := by
    ext f
    simp only [G.incidenceFinset_eq_filter, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h
      exact (Sym2.mem_and_mem_iff adj.ne).mp ⟨h.1.2,h.2.2⟩
    · rintro rfl
      have edge : s(u,v) ∈ G.edgeFinset := by simpa using adj
      exact ⟨⟨edge,Sym2.mem_mk_left ..⟩,⟨edge,Sym2.mem_mk_right ..⟩⟩
  have h := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [common] at h
  simp only [Finset.card_singleton,G.card_incidenceFinset_eq_degree] at h
  have sub := Finset.union_subset (G.incidenceFinset_subset u) (G.incidenceFinset_subset v)
  have card := Finset.card_le_card sub
  omega

end SharpRandic

namespace SharpRandic
open OMA.S_arxiv_2402_12884

/-- The one-edge graph attains the bound and forces any universal constant to be at most one. -/
theorem one_edge : matchingNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
    randic (⊤ : SimpleGraph (Fin 2)) = 1 := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  let E : Finset (Fin 2 × Fin 2) := {(0,1),(1,0)}
  have dartsE : darts G = E := by
    ext ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> norm_num [darts,E,G]
  have cardE : E.card = 2 := by decide
  have matchE : isMatching G E := by
    refine ⟨dartsE.ge,?_,?_⟩
    · intro e he
      simp only [E,Finset.mem_insert,Finset.mem_singleton] at he ⊢
      rcases he with rfl|rfl <;> decide
    · intro x hx y hy eqn
      change x ∈ E at hx
      change y ∈ E at hy
      simp only [E,Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact False.elim (by revert eqn; decide)
  constructor
  · change matchingNumber G = 1
    unfold matchingNumber
    apply le_antisymm
    · apply Finset.sup_le
      intro M hM
      have sub := (Finset.mem_filter.mp hM).2.1
      rw [dartsE] at sub
      have card := Finset.card_le_card sub
      omega
    · have mem : E ∈ (darts G).powerset.filter (isMatching G) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr dartsE.ge,matchE⟩
      simpa [cardE] using (Finset.le_sup (f := fun M : Finset (Fin 2 × Fin 2) => M.card / 2) mem)
  · change randic G = 1
    unfold randic
    rw [dartsE]
    let normal (u : Fin 2) : Fintype (G.neighborSet u) := inferInstance
    have degrees (u) : @SimpleGraph.degree _ G u (normal u) = 1 := by
      simp [normal,G]
    have anyDegree (u : Fin 2) (inst : Fintype (G.neighborSet u)) :
        @SimpleGraph.degree _ G u inst = 1 := by
      calc
        _ = @SimpleGraph.degree _ G u (normal u) := by rw [Subsingleton.elim inst (normal u)]
        _ = _ := degrees u
    norm_num [E,anyDegree]

end SharpRandic

namespace SharpRandicFormal
open OMA.S_arxiv_2402_12884

private theorem degree_sum {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, G.degree v) = (darts G).card := by
  classical
  let eqv : G.Dart ≃ {e // e ∈ darts G} :=
    { toFun := fun e => ⟨e.toProd,by simp [darts]⟩
      invFun := fun e => ⟨e.val,by simpa [darts] using e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using G.dart_card_eq_sum_degrees.symm.trans (Fintype.card_congr eqv)

private theorem reciprocal {α} (S : Finset α) (w : α → ℝ) (pos : ∀ e ∈ S, 0 < w e) :
    (S.card : ℝ)^2 ≤ (∑ e ∈ S, w e)*(∑ e ∈ S,(w e)⁻¹) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun _ => (1:ℝ)) (f := w) (g := fun e => (w e)⁻¹)
    (fun e he => (pos e he).le) (fun e he => inv_nonneg.mpr (pos e he).le)
    (fun e he => by simp [(pos e he).ne'])
  simpa using h

private theorem projection_sum {α β : Type*} [Fintype β] [DecidableEq β] (M : Finset α)
    (p : α → β) (inj : Set.InjOn p (M : Set α)) (d : β → ℝ) (hd : ∀ v, 0 ≤ d v) :
    ∑ e ∈ M, d (p e) ≤ ∑ v, d v := by
  rw [← Finset.sum_image inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hd v)

theorem sharp_bound {n} (G : SimpleGraph (Fin n)) :
    (matchingNumber G : ℝ)^(2/3:ℝ) ≤ randic G := by
  classical
  let E := darts G
  let d := fun v : Fin n => (G.degree v : ℝ)
  let w := fun e : Fin n × Fin n => Real.sqrt (d e.1 * d e.2)
  let D := (E.card : ℝ)
  let B := ∑ e ∈ E, (w e)⁻¹
  have dpos (v) : 0 ≤ d v := Nat.cast_nonneg _
  have tot : (∑ v, d v) = D := by
    dsimp [d,D,E]
    exact_mod_cast degree_sum G
  have wp (e) (he : e ∈ E) : 0 < w e := by
    have adj : G.Adj e.1 e.2 := by simpa [E,darts] using he
    have l := (G.degree_pos_iff_exists_adj e.1).mpr ⟨_,adj⟩
    have r := (G.degree_pos_iff_exists_adj e.2).mpr ⟨_,adj.symm⟩
    dsimp [w,d]
    positivity
  have d0 : 0 ≤ D := Nat.cast_nonneg _
  have b0 : 0 ≤ B := Finset.sum_nonneg fun e he => inv_nonneg.mpr (wp e he).le
  have absB : B = 2 * randic G := by unfold B E w d randic; ring
  have mass : (∑ e ∈ E, d e.1 * d e.2) ≤ D^2 := calc
    _ ≤ ∑ e : Fin n × Fin n, d e.1 * d e.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => mul_nonneg (dpos _) (dpos _))
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul,tot,pow_two]
  let S := E.powerset.filter (isMatching G)
  have empty : ∅ ∈ S := by simp [S,isMatching]
  obtain ⟨M,hm,best⟩ := S.exists_max_image (fun M => M.card/2) ⟨_,empty⟩
  have size : matchingNumber G = M.card/2 := by
    change S.sup (fun T => T.card / 2) = M.card / 2
    exact le_antisymm (Finset.sup_le best) (Finset.le_sup (f := fun T => T.card / 2) hm)
  obtain ⟨sub,swap,inj⟩ := (Finset.mem_filter.mp hm).2
  have inj2 : Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) := by
    intro e he f hf eqn
    have h : e.swap = f.swap := inj (swap e he) (swap f hf) eqn
    simpa using congrArg Prod.swap h
  have amgm (e) : 2*w e ≤ d e.1+d e.2 := by
    rw [show w e = Real.sqrt (d e.1)*Real.sqrt (d e.2) by simp [w,Real.sqrt_mul (dpos _)]]
    nlinarith only [sq_nonneg (Real.sqrt (d e.1)-Real.sqrt (d e.2)),Real.sq_sqrt (dpos e.1),Real.sq_sqrt (dpos e.2)]
  have wm : (∑ e ∈ M, w e) ≤ D := by
    have h := Finset.sum_le_sum (fun e (_ : e ∈ M) => amgm e)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    linarith only [h,projection_sum M Prod.fst inj d dpos,projection_sum M Prod.snd inj2 d dpos,tot]
  let m := (G.edgeFinset.card : ℝ)
  let k := matchingNumber G
  have dcount : D = 2*m := by
    dsimp [D,E,m]
    exact_mod_cast (degree_sum G).symm.trans G.sum_degrees_eq_twice_card_edges
  have countM : (M.card:ℝ) = 2*k := by
    exact_mod_cast (SharpRandic.matching_even G (Finset.mem_filter.mp hm).2).trans (by simp only [k,size])
  let F := E \ M
  have incl : F ⊆ E := Finset.sdiff_subset
  have restCard : (F.card:ℝ) = 2*(m-k) := by
    have eqn : F.card+M.card = E.card := Finset.card_sdiff_add_card_eq_card sub
    have realEq : (F.card:ℝ)+M.card = D := by dsimp only [D]; exact_mod_cast eqn
    linarith
  let a := (∑ e ∈ M, (w e)⁻¹)/2
  let b := (∑ e ∈ F, (w e)⁻¹)/2
  have bpos : 0 ≤ b := div_nonneg (Finset.sum_nonneg (fun e he => inv_nonneg.mpr (wp e (incl he)).le)) (by norm_num)
  have total : randic G = a+b := by
    have h : (∑ e ∈ F, (w e)⁻¹)+(∑ e ∈ M,(w e)⁻¹) = B := Finset.sum_sdiff sub
    dsimp [a,b]; linarith only [h,absB]
  have matching : (k:ℝ)^2 ≤ m*a := by
    have cs := (reciprocal M w (fun e he => wp e (sub he))).trans
      (mul_le_mul_of_nonneg_right wm (Finset.sum_nonneg fun e he => inv_nonneg.mpr (wp e (sub he)).le))
    rw [countM,dcount] at cs
    dsimp [a]; nlinarith only [cs]
  by_cases positive : 0 < m
  · let v := Real.sqrt ((m-k)/2)
    have vp : 0 ≤ v := Real.sqrt_nonneg _
    have diff : 0 ≤ m-k := by linarith only [restCard,Nat.cast_nonneg (α:=ℝ) F.card]
    have v2 : v^2 = (m-k)/2 := Real.sq_sqrt (by positivity)
    have fv : (F.card:ℝ) = 4*v^2 := by linarith only [restCard,v2]
    have coarse : 2*(m-k) ≤ (m+1)*b := by
      have point e (he : e ∈ F) : (2:ℝ) ≤ (m+1)*(w e)⁻¹ := by
        have valid : G.Adj e.1 e.2 := by simpa [E,darts] using incl he
        have small : d e.1 + d e.2 ≤ m+1 := by
          dsimp [d,m]; exact_mod_cast SharpRandic.endpoint_degrees G valid
        rw [← div_eq_mul_inv,le_div_iff₀ (wp e (incl he))]
        exact (amgm e).trans small
      have summed := Finset.sum_le_sum point
      rw [← Finset.mul_sum] at summed
      simp only [Finset.sum_const,nsmul_eq_mul] at summed
      dsimp [b]; nlinarith only [summed,restCard]
    have fine : 2*v^3 ≤ m*b := by
      have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
        (r := w) (f := fun _ => (1:ℝ)) (g := fun e => d e.1*d e.2)
        (fun _ _ => by norm_num) (fun _ _ => mul_nonneg (dpos _) (dpos _))
        (fun e _ => by simp [w,Real.sq_sqrt (mul_nonneg (dpos _) (dpos _))])
      have less : (∑ e ∈ F, d e.1*d e.2) ≤ D^2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg incl (fun e _ _ => mul_nonneg (dpos _) (dpos _))).trans mass
      have h : (∑ e ∈ F, w e)^2 ≤ (F.card:ℝ)*D^2 :=
        (show (∑ e ∈ F, w e)^2 ≤ (F.card:ℝ)*(∑ e ∈ F,d e.1*d e.2) by simpa using cs).trans
          (mul_le_mul_of_nonneg_left less (Nat.cast_nonneg _))
      have weights : (∑ e ∈ F, w e) ≤ 2*v*D := by
        apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
        rw [fv] at h
        nlinarith only [h]
      have prod := (reciprocal F w (fun e he => wp e (incl he))).trans
        (mul_le_mul_of_nonneg_right weights (Finset.sum_nonneg fun e he => inv_nonneg.mpr (wp e (incl he)).le))
      by_cases vz : v=0
      · simp [vz, mul_nonneg positive.le bpos]
      · have vpos := lt_of_le_of_ne vp (Ne.symm vz)
        apply le_of_mul_le_mul_left (a:=8*v) _ (by positivity)
        rw [fv,dcount] at prod
        dsimp [b]; nlinarith only [prod]
    exact SharpRandic.sharp_scalar k m (randic G) a b v positive vp
      (by linarith only [b0,absB]) total (by linarith only [v2]) matching coarse fine
  · have zero : m=0 := le_antisymm (le_of_not_gt positive) (Nat.cast_nonneg _)
    have kz : (k:ℝ)=0 := by rw [zero] at matching; nlinarith only [matching,sq_nonneg (k:ℝ)]
    change (k:ℝ)^(2/3:ℝ) ≤ randic G
    rw [kz,Real.zero_rpow (by norm_num)]
    linarith only [b0,absB]

end SharpRandicFormal

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_12884.main := by
  exact ⟨1,by norm_num,fun n G => by simpa using SharpRandicFormal.sharp_bound G⟩
