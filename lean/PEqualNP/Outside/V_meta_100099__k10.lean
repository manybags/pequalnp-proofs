import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100099__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938439574841031703020961792 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446743854665695232 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4294638592 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (64736 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4294639104 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 6 → Bool) : Bool := (18446744060824125440 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 5 → Bool) : Bool := (4294900736 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 5 → Bool) : Bool := (4294901248 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [11, 15]⟩], 16⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 7 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


def F_3 : List (List Nat) := enc2 4 4 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x10000000000000000000000000000000000000000000000000000000000000f581f0005d800000000000000000000003300000000000000000000000002ea08800125000000002ca000000000b3592b20000000000000000000000041ac758cb140000058800000000000000000000000000000000000000000000078002c300000000000000b080017402a00067000582b00002bf0000000e9ea2e600000000000af8000000002095eabc000000000000000000000004c7a49200000000000000576000000653d079c0000000000000000574000231722e20015cab83ccadcf2ab60000004b800000790f19702de000000000000000000000000000000000000000000000000000056a158f11e1568780ef800000000ef0000000015980056400000081562ac0b716d2d8000000cd000abc002ae00000000000246000000003ba000000000000000000000000000000000000ee032000488edaad558aac001da0323ec908fa2d63e4ec80007248040000000330000000005a800169000aa954800000000322a854e001532a53b0a900016823e00000000000000b38002cca8ceb80000000000000000a88002a1540a7d4f0000000000000000000000000000000000000000014e8b2538a6cb28000000000000000000000000534a640011e00075800164000754000003a8000b1a982c400000000000000000000000000000052e58458800000a58000f80e81cce9855000000228003a42580000000074400295000a5000000526000e800052400000000522a400000051ea38e79ce51aa3145a8a000a254428750c00000000000000000000000000000050aa10b0000000001418000000014115f000a040015e000000ae800196000000000000014027f0000006527e39a9f40007f0009f0000002b8254000000009ec0015b4f40013c8004f00000015a1ee7313b8004ec564ac2750009d0001cb2ae558e5000000000000000000000000000000000000000000000000000013980000000000000000000000004e40e08e81c0000000000000000000000392000e400000000000000238001388372360c4001c70000000000000015138072000000000000000000026f1ec9b87a80038c000000000009b40000000000000000000000000001e8000000250001c400000000714000b00007100d91a028555361544d6000001c30a64640800000054c00000000000000af4d41040000000000134800000708381520c600000000382000000002303cca88940009a133a66380000000c908845c098f20600bc170290003c400093000995321bf4c60000000000000000000000000000000000000000000000000000000000000624c40007815000000000000000000570000000000000022c3bca78ad4c2538000000003b8000ed00000130000000000761be0de000000000000000025f000000000000000000000037a2b055800378148001bb0003203082d29a0b08a8000006e8201b94bc248dc25d0000012e0eb000000001b74b6000000002986d80000022800000000000968a58000000007500036a528da0e9366524d91b100044c002593606bd2c0000000000000000000000000000000002570000012b0002906b83f0e8000000001ad0009552a000000000d61470004480000000094c0000022200000252356001288000000000000000000000000354941279a93501f4000e734e0fc730241ca000d324e34a1f0a300000000126800498440d200000092d252491220000024848e918d194518e000000c648a688d090f00000122243484000000000000000000000000000000000904480c5000000d00000000012010e28823c0023f0000007200033e0000023e0000000000047a0000014321a4300019e2163105500033a1b88519c0000011e08e11a0000023b0860000000033623036800474668a10a93320840b81202c0340580800601c05005,
0x146e8d80000000000000000000d5c00000000000000000000000000000000000000000000000000005040000000000000000000001ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa94000000000000000000000000000000000000000000000000000000003302a00000000000000000000d5000000000001a9b52000000000000000005380000000000000000000002356a28d1198006a08c80034f462000000a632e38c52a301480000005132c8bd1713f27c001a70e2186308608c0000000000002128b40034d6988b0cab4b45665000000000000000000000005fa2a694d25a434768c001a28000000000000000000000000000d11a1b42000d05a000067e00000000000000000000008a470a2844e8991282b0a013c2704d44888d1133e326cf59e33b674ce400000000000000004428810fa1e1c08750e19243637cc888b27a6409e000000000000004348650c33866e85d0b06031e2299b13b66a2f99a0040004e81f07b1bcccd9910800ccc59832f0000019732d658cac000006540800780e00000194809002008000000beca0003270000000000000000000000000001930000000000000064a000000000000000032400000000000000c8c000000000000032200000000000000c84000000000000032000000000000000c7c000000000000031e63a000000006380018d8000000018d31900000000000000c6000000000c5d8b0000000018aa15628c4d8931120e000000000000000004227200000000000000000000000000000000000000000000001882140000001e800000000518280000000018e000000000a261e4e00000017a000000000541780030e000001098891ba00000000424000000bc31a4180000061a0000000000000000000000414000001420000000006c2203d0000001b00000000008c0c000318000000870220d400000000c30000006161ac43000000000c58000001e435078000000000dc0000003484c42200000000034c280005d04e628000000b8000000000006240010400000000000000000000000000000000000000000000000000000006120005d800610000500770000000000000000000188174c1d8300026ec149b00013e2e5820000000006d89e420000000000000000013509683c0020e00000000000000c0c00000000c080000013ac05068000ec0f09a18700016c8189c0001281a20c6000000005a0b22e00020b5febf8000002663697e800000bf0000000001609920a5f68257d2f9000001041315f0bdd03a061b2bd97a9025e8000000492020000000040a000c300000000000000000000000000000000000000000000000000001799855e40006c2f15e00009809b25e00000000000000000000006100000030600000000408400000000000006b92e5de000000005dc001768d64060000000000000000000000000000000003fd0100025a001760001fc3f4241820001d4000005d615c1d9811aa0017503310a60174ae8000b9c002e65ca4b100800000000958005c88004d0005c6b88ff9fe000b840012a000001700000d0b7cfeade0000016eadc0000016d8001a8000bf80000000000000000000000000000000000000000000000000000002da5b2000fe1fb0000016c08400000000000000000002d73f4b58fc8005aab50bf0003f026400000000000698d2000000001f75a6000000d10000000000000000000000000001690000005f4fb0003eab44be0002f6b40681f42f44a4001280002dd679f319e7c8f88b613000000000000000002ce59a11cf80000007bc0000000000033800000000f72cc2f23f0001270005e1658000182d45a000000000f69260007b01d0002ee0000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6dad000000000000000000000035900000000000000000000000000000000000000000000000001ac23947000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x11369f01006c00c9ec152730989d426a7709c9e427c7e2966bd0c48418e1ac240a10b96c8229b1620ecd8abb1628ebd89bab42828d84bb462cac8cc27f5741bc9d78720e000bbb1363320e40c7a6ee1c12f0cd560141a69c3358054d4a2e34a4f8520023564644f81734e9acd1a6a552791569e5142170d8b10146c25da3167568500031935d6cedecb84780183689b0d6121c08af6ec320388a59721e6570191482f83793a768c59d5a14f76b79591980011ea429af43001c85a1521263887800001c788310c416854f6005166c58dc30e1d12090547a0901a80306d4314913fd172b083808a0d4bc82c448094190811e41c15304c5400700284c0406f274001bb8706f2dedbfb80704e10bbf1e42041cf628600a2cd891b561c3a23f2088f4120350060da8629227ea2e55c038010de4e8003770e0dedc03842efc7a0941d8420210520d4bc01001ad100a49d8ea5e63231e44b0290a26c003807085dc0341d8420229286d43001835a060da8323e94a90c6f1889ed6347d60a06c83e42c3793a0001c1bcb822ee41c04a0c02283d0c20d42e82d9ba130100038f21021a85d9b20e02202405a0d42c82d0ac1333284c04000e3c8418710b42c0100197e01202e182428265040380100a34e9a2854260200071e61ccb084a4200800cbf0090170c120c1315001c008051a74d142a130100038f30e65841d208060da4d43584891c53a3d9b20de4e8003770e0e28baa7700c1b44d86b091210a647b2901bc9d0006ee1c1c01734ec01836a0c0d6122431bb8f66c43793a000ddc383822e29b80306d1361ac244842291ecd806f274001bb8707005bd158204fa8a13d8e04feaebc39070001c1392744ec9e0bca2800c1ad0686d13722cdec8418ec7cfb3183e7088cf41d33a430039073284251590b6961c452b8115f2e43cb864dd2f9088a417c82d3b5192b28353bd1b4f083c4a51f2b61bc9d3bb632ac8cc7bb5bced18b00035e439089770126500390b0da41cca10945706cf900800800cf610d43145cac00700243c00000e3cc3d8b804414831079ec00e4242110732905cf700800800cf610d42e42d0b5172ae01c0090f0000038f30f6260110520d50c04508a8841ea1d06a86416a1400212a68a151427c0405e00627b07a5dc3d78720e9fd5d17b5720003816e2e05c8ba2724e89d93c71f57a66158a2955ed2556b48556d1d54b4654ed14d734a56ac47ddadef0e41c002b2330cb3c39070009fd5d32bf0e41c0017b572cabc39070001bc9d0153520bcd3a2d34a4f8d193d95c064520021422ec4f822b84b0edeabf55866155abd552ae953ab955ecccd5803562cd0d68bde3c01559b3535e4eba9107362c41d5a14146c25ddb19768c595ab11001e1c8381534e0b8d293e3464f6570191480084f829142218d4b43b8eb26dd2bd35e4e8d68bd35600f8f005ea441d53ab9552ae8d8b1075685051b0977cc6dd9b15f76b7800787556af40a9a505a68c9ecae0322900109f0442843c1a968469da05bd57d6d95d1af2746b45e9ab007c7802f5220ea9d5c9b1620ead0a0a3612ed18b3af627eed6f000f0eaa55d01995e0a0520023440544f8351421a0d4b4134ecfcd2b3eb7eb06da2b935e4e8d68bd35600f8f005ea441dd5a14146c24d8b1076cc5dd6b12f76b780078754eae5936285ea001e42f564b8a17a800788c79926285ea001e131d6478a17a800780c71916285ea001df31b6438a17a80077ac69906285ea001ddb1963f8a17a800770c618f6285ea001db3176398a17a800768c598d6285ea001d9b156318a17a800762c518be285ea001d7b1362b8a17a80075ac490a6285ea001d5a14661eed6f00056ac4597fbb5bc000d8b1065deed6f000146c2593fbb5bc003142f56238898830e169895890060bcd096f627627c780283a650dd97ae29429d488386e652ea984f8666228996e1b6298758b61f6338858de2b63a003ddade,
0x12769e09fa6b2820f89e8238a09a81ea5e6aa331a58386c0259ab08069c0c5a6018b2283ec38b7b3840ec909eb141d6c40494f8080350064f60a83684a0e216e4103f9183b6450eb9302493c84f4ee1393a84d4e61301d80d28a0392481f4feae83793af0e41c0075265ac7d90b17632e05c1b8b72adf9c33882ee9e40483925a0dc7e45822114c3e000074d3daa03c2769e0048371fe0e44245b28d1383d800074d5da503c27e9ac0b23f3a691c2224312a914392410a95746b5530655503a0380120dc1d03b01a9240f800ea4c5da6b4a6a80f22826a46250c7313f1ca4ec7246520114423800288c65a6b6107a9783f2100234809420d0bf0746190800ec6009cb802e278010a10d52d0203144ba83c4a10b0db47c5ac1b12e43c0021301082d0a90d42fc7c01bb462c28d84bb1628000d58a420c02002b1643285d08a19001c780410d42e8650801121801d0695a4169e48488da3ab320c84621e001098082161b60d89741e2528f8b5001c788300800ac598a25d00800d6700901707461c132820018c80661c01084a5800800d6780901707c85c131500018d80661c01083a330145052c13d35c000a213a27c50a3223100c1b48086b2075f8b2d9d12c9f1151793ca1bc9d000687d49b03765606b1ca87046086924a8d0009191f54b43405922a8c486a2d20a8a0009191f248a96868061754ee5c5371734ec5bd159793cae2c8db831e6e045787114add8641ae02a6a4179a705c694169a30506b4cb4c326f2ec824b90f32b80c8a44d4c385a1770f40182f71e4186ad2f34d08ed083383c2771407244721c4e8051431be5050d13f1144f4c794501c5ed5c9b1620ef98dbb662eed18b3ab428003a924647e830061754ee5dd061714dc5cd3b16f4565e4f2b8b236e0c79b8115ede08b87114add8641ae02a6a4179a705c694169a30506b4cb4c326f2ec824b90f32c06dcae0322913530e01602044a0a02283d18a0d46084519c131504180390d27e42c539094ba84c0410f000d0833c4721cd3423c501c86ad2f17b5726c5883be636ed98bbb462ceb5893ab4280012323f2844ec1ef1e418054d39c6346710d495434a54e6105d97421e5c01713c00850a2d35a10e57a6835e2f8d8b1077cc6ddb317768c5851b09f76b7959198000d0da61aa61e291350179720684f002358054508263520bcd382e34a0b4d182835e2f9da316146c24d8b1075685159198f76b780034c35429257a6800427c0b8a104d2e409cae024c6467b0e0162947100811282808a0f4628351821146707054c131504180390d27e42c539094ba84c0410f001c7c018a3612ed18b3ab4280012323f2844ecd5a5e14c4e8051431be5050d13f1144f4c794501dd4c02800e3c4252323f4ba05923aa148aa8121a9f482a791fa9d00092196d684b8018358760da4c24994f8f83a43793a000de1c78702de8f80390b0da4351f10911a41c4641b12f09468c1908c00087314640c5802a2e02a6a4e29a72a4694e01a337e6ac094bf3192dc084b30d32c425caf04c6c5883bb632ecd8abaf626eb5893ab428001879ae35828516a284f289d3ba264ea89539a24f0e41c000702f279456c901725c80606a00c5e4dc86d0b05d52e97136e5bd2e17b5721bc9d0000e05d9c6b7e69520cf22b855c655870f1354054d693e3520bcd382e34a0b4d182895c064d8b10756850001aeb642949f170560141a111695c065d5a140016c8529ad27c48d5805068c544d6015356654d4a2e34e8b4d293e3464f65918a1480084f841b6e7a2e88396f6bedca85b0e09785085c55eadd569e5556ad9549e454ead6d90458fc52cd7a1890831e3d8e8362c41d7b13146c25e42f5564661d5a140005dd89b0e63326641c816ee4f40a9a72a468d341ab0c46b421cb70692d442cb30ef2bcc489e0042943c9a92a8694a9cb8478d09515b604b6e040dba0396f0b9d7e5e8de898b7c1b2df82c380,
0x1025304444b70212d4355b50d12bc1300700304c5410f001c7c01c7c1d2f018e2b2330f098e86f274ef58d3b362aec58a3ad624ead0a0003561c0b7d94142790048395ca0dd743484b6d28dc9780185dc491754c85cd3197137c5bd314805fb2097fc990b65ed5c800074cb5cab7e6f91301e550aa41c4dc80c2e2300bb8e12ea308b98c12de2fcbc8a40e0018368594ee77d39ab10d62793dab04f25b53a96bb0c0e2cb855b2a776c98804f87155892435a0d9a50d46b6611ac92e6ae60c1e21c488059209918bc51e2e1ac8b46ae279a449207dc50212f6ae43793a5646600075298771d91a3e484919bf1413be01c86a3f2124308590a20e2a613ad583e5f20e8cf0004398cb1b646024e300721254c8780098c09eb425c6587266613849207fa980521665c86b54e3e00de42f5784c74001ab14827ca124627a020831ae1e05e0064990b65d4611731825c46016f17e5dc70a733b09dcb517b572002c42786c2e553a27a0e2664781780192642d9751845cc609711805bc5f9771c21c00306d0ae9d4ef2793b41ac24a7b0fe9dc65a732cd60831d96569628edd8903161c8fd8123c9f0e29ad230ac491b4d0e8d2d74b4e5d6d184cb455c0d81020380120dc4d35a2a755c585550e554ce8d4f39f53547a4402c0f48437b04adfc0e394072e3032b8203ae000a31802690da92416a36dc3bdbb06974020dca14572050dbe06b6f0114b802e8380889e004844ad8a10212c83151e3e12d807b120ccc590c80400800c41b2603601c00a130100ec06a4903e82d0a90d42f0582141b2130ac47a0d0be8fd0675300b124a244a12113ca2c51047148d3c5f0fa5ed5c86f274ac8cc3af626ecd8abc85eaf098ebc0638ed98bbb462c28d84800e3c02083109ad25092313d3562926395338a9f4ccb4f1fad1d7136030ad341d34b5ced156f836012ac4ba9ad06e0e4a983b01bd4c02c4928913ca2c51047190d738e03cac8cc000e3d5a49ecc764ec5ee5b19702e0dc6b956fc0f2a75566b454d1407169a9e513a7744c9d512a734485e11578720e000d67525609f0e28060da160388e19040fcbb1994ea75d399660d627d3d9e14f2acd3b9dfb160c6c4818b06a9ec091eb2e1543793a000c9d8bb81706e35c7b956fcd69a234a698d85a334e4fa664781780192642d9751845cc609711805bc5f8702825ed5c800702e0dc6b956fcd29b0d88b149d93c06a4e49d0bb1990185bc289750585c4159731232184e4840b520cf206c00c5e4f297b5721bc9d000702e0dc6b7e695622c506a2ec1c0a08a821a8e48599900043a098a800e424a09071500008710a21904c5425800a8648400720e7000380121e0038f80314a1e58c013768c58001ab972c9c8510c636c59870083880450695f41e251088c9a5c7ee8f8b5a447d1058890088ce158c483e42c038014260200071e64ec6d8b30e01041ce000400620c0480b856312098a820c01c84a5800a8b99087162e03d8a84061e8b66088896e0425a86a00e00487800e3e00d8c01335e2f85287977ac69d9b15762c5159198f76b79da3160006ae5cb27358428860a137e0289da1e27a4f0a099127e640a280e286877a9805001c798c83c48c904aa00a2768789e93c4800591fa0c07abc4a1a5528251c9f9ad48ea7122a9b486a6a2faefac6bc0a280e49207fa9805001c798cb276b40e4a9815352714d395234a700d19bf97e6325b8109661a65884b1400084f95335e2f8d8b10776c65d9b1575ec4dd6b12146c2559198f76b78000a43586a8a901534e718d19c4352550d29539841765d08797005cd8b1077cc6ddb317768c58001ae3586a84f95300800c5b00569d4853da0c02282c4480919e83da7a116a10705490600e4349f90914c42c53a1301043c000070020018c94248c9049df1e43c05923a2048a87d21a1e4828751f8df49207c0003cea450d0e81648e88122a1f48687920a1d47e37ca100a,
0x10661a80306d0b25e4f297b5721bc9d00062ee05c7b7e0e05c8b85874a40241cae306eb840003a8940f2a73474920084f88714209a5d87095c0498d97c61c02e098a821e0038f803146c25db317756850000a435707c049f00185d46116f17e5cc609711805e4521773961c00306d0ae9e552a735461ac3aa775589d555d820c762c18a7c38a6b421b4f1fcd0833c5235111cd093e014504efb111f6ac491b7b04adfc0e38203b4647b5b70ef6ec1a5c60536f81aa0e022278012112b6284084c22352c83151e3e12d807caf1e2c88beb120ccc590cb0f166cb0698040088342f80700304c5410f0014d142d172ae84c044151170582141b213098a1a0b31cd189544b4904ec5314501dd4c02f1f0065ed5c86f274ac8cc3af626ecd8abbe636ed98b8a3612000a10a43564188480248c0f49e0082b677d21a1b47e8300075248cc8e61dc76fc504ef80a2829249fa48000508a213c27512d2423906c02520954076037a980500050b8f31947c9189e13a69a0e01e245014504ef93f0f690c4ac4f10954c1914501c000a175247d30ee3b236fc9189e13a6940e51f8de4840589f00a48a1c8a083eaa815a2803a28a0392481f00050ba923e48c4f09d34d0789001ba3900c1ac1986d26321415c7e2261bc9d000702de838171454018358b80da162478ac9042443793a000e2dbf0702e68a50b10a00e8443f10911e41c6252016d0a84190d42e02405c1315043c0071f0bc01c5a00061cc9d8c8034501f908216a402d8851bf63004d9301b354548d6a2898c0f25c06bb9607ade81471e1d9c08330d4018369319263be4282b8fc44c86a1701202d879258262a087800e3e1780397814a066578266f6096db878784c75da3165646603793a75ec4dd5a14000c4001870142918a117137e3792101627c029228722820f920964aa815a2803aac44bc1b00907289c9da2627a8941e9446b40dda601a6aa14da585268e1bda184368a3c81d80d28a0392481f47e87ba9805e3e1780397895e09a5884b9661a65b810982221deb1a766c55d7b1375ac49d5a14000c41870a148c50a5ccc735a8a00513f0f65052944f10916496800288509a53542784e81ca270120dc4d03925317c73c4818c0001d3446b60f09da260120dc1d03913314411c4a1200001d34669a0f09ea2500427c208a10d17441cdb40c8e542db785f12604947d29428d84bc85eaeb5892b23300018832d1481c4bb9cb39683112d182eec3c92800623048019770042842e09f0836c822dd1072dd86c3950b71ec74498124c3c59b2c1a704c5410f0014d142d172ae84c040a3612ead0a3c85eaac8cc000149c783897700a56008a114ea83cac20d2ae82d3a00042545cab8060da128388e19143acbb1930d627d3d9e10de4e80071e354ab8a124670ce3d8fb27b2c78444a0a02241803a112b283c7b10b33442445d182ef051652130104350b80901704c5410f001c7c2f00716800188b0e41800d1280400ab4001977a447328c9cb01202e098a821e0038f85e00e2d00031161cc6906a2401450c6294148a4fcd113d28911833c483fa4ed1014501c003a934461cd081e9440872bd341ac2a42946dcb13b66ad0fb1b52cc3ce731043c9190655752b52d44b4e402d3423b453fcd0833a3e45914c3e4501c91206344721ceb58900007bd489da2000c1b58006b5ed628edd8123c9f0e2b831e6de08b87114aac5149ae02a68c144bb2092b80c8a42a46b4a81a94ce69d331a54ca1bc9d7bb5bc6c5883b662eead0a000ea4d11a79aa96276c0109f10e2940c8a10972ec384af1e32c0498a3612ed98bbab428eb589000622c398d1ab43ea412320ca98a38007526208fd0f00a2826b09ea5427694c0014427c50a2e1ac33f0a0fc90a00ec90e390911e41c624c431b0a841dc90cac980db8d30f3181e0020081a8035cb03c4350b80545c1b49838f47c02405b210e2c5c07b15080de43230f,
0x120c4949ec801d52081fc981245d8a0b76460003a931965ac38d6360686c4d8ab17694e055838371ae55bf06ab1162838125022834afa0f2bd4b8fdd2a5a8c980db2206131813cc20ba278010a10d4294834b4081330aa9aa32c84464d223e8c6892b4d08f1407331824ec502331024c82c44c2b18909c4741f21707054c181190503632c1a6c3c598091460f10ef5300b04c5410f00001c00d172ae84c043c263aef98d8a3612ec58a3c85ea0038f14300a41c8580c2ea9dcb8a6e2ee7b0b9a762de8acbc9e571646dc2a6c7063cdc08af6fc709bd1c16f045c388a56ec320d70153520bcd382e34a0b4d182835a65a6193797ac325d9049721e65b18b96462a580db95c0645217e68419e238c561e2cc048a38262a08780000e0068b9574260201e21dea6014bdab9362c41df31b770c61db317768c59d9b1575ec4dd6b127568500071e28641da621035465821caf4d06b0a9000686d30d50a42fc10e57a68358548528db96276da720135687e29a4f68419e238c568a7fa24247078875d6b12001d48a1b0e622d318d1250080145980324a00004006825459878b300e42d21907482425214312fcc3c92802008014698070024350bc1315043c0053450a84c04000e3c021960d349050c7344a2551442383c4584ecefb1408d0604690800e42d0b21119549c6831f1e92fc82dc2104d3818b4c030e182558a1396202d48a0dd21c554850585d0063492d2d1c3197707f614995830af20c2c06c00c1ace8b94072e3032b22060c6009dd008331813dc81433082ecb802e278010a10212d80783b01a514071793cb718ba34b0708fd0f1070d84350b8095970549330f16745caba1301104c5410f001c7c2f0072f0eed8cab23305ed5c86f274f217abc263af018e3be636ed18b0a3612ecd8a80000bd485237e4fac5c9e0702e45c1c0b8b6f8de8b7383b0cc40d59780f64f8adc4f2fe0d8048395c9548225503a09192994343a0ec0694501cd2c1c000ea4df93eb172781c1c0dc770761b8f4c3632c8dc6b4869ad3d8a93a0788b0048371f80e49583d45914c3e44c3460001d23e690d3c9d9df14e4280393a47e424a9a4708954c190380120dcad93f4d650d0e83d4bcd804b356100d3818b4c03167081d9213d6283ad880920ec0694501d718ba10f000c88182b2330003a937e4fac5c9e381716e0da523ee3c418861ab98731d8cb950d67453d51c59a8410b419476c3c59d172ae84c0441315043c00000e3c0158a90b39e29c9d00a21401c9e9ae28277c8495348e112a98320700241b95b27e9adab12469cb09a60cd560714d691821e0001d80d28a038a1a1dea601486a17e3e00ede022b7c0d6e302998c09d910309841744f0021420425b00f77cc6c51b09766c55e131d76cc5dda3160006ac830a4078021bf27c62ed28dc80a2761f0a083e27a08e290fc8a00e800144284d35a793e06e56d35b56248d2cb92b038a9f529d874a46b4a8b474925c5151734521c4dcd533a35454a54f39e9100b2431bd1352593e014504efa412a80f4adc4b4904f4a993b14c8fd0603b01a514075684b8cb069d3450a84c0424903fd4c02cc2234c88bec26286c6009cb802ee000a5bc044e080edbe06ae2810dc6052e3032dc8142e380f5ca144e501cdd0082dfc0e5bb068dec12db70ef2c8313120cd0582137d1036e44289e004284084b601ec590ccb4080c5023004008024f841e218295098031070ac47b2603601c00f1f00706046ab2330f098ebb162828d84bb362aebd89bc85eaf018e3be636ed98bbb462c000a14c735641884a462a61624103f0d8018bb141b160c43589e69e3f6c4818b262001b00969a915aba6b0728fda5838076035c5021aae2c1220164863789f00a28277ca280e4825511fa0c49207fa98050de4e95919800050b8f31764730ee3b19702e0dc6b7e48c4e89e03c0e16193ea530185dc1f96f29e5d41648316f2483b484,
0x135b14072802008015173210e3304443150812d43531701f2dc08009016c3c094af04d04c5410f00001c00f1f006f098ebb462cac8cc3ab428ecd8abb1628ef58d00007a6ac50a7d0d64fc8901141a17d088c921001d05a15a445e883a336341c25d0a0b7e075c1875b160c5a78fe8a469c9e00a28242c8599f41ea0a141f9a58b59921c7988636e486571a61eca9dd6b24ba2e1ac426020a280e276883a980521a85c0100400a8b9908719822218a84096a1a98b80f96e0400480b61e04a578268262a08780000e0078f80376cc5d59198780c71d5a14766c55d8b1477ac680003d3562853e86b2844f88580721223c8388e85420e1309864c06d9103098c0f2610bcb9607ae382171e27dc589eb2e156c98806b6611ab9838bc51e2d1ab21a85c0100400a8b9908719822218a84096a1a98b80f96e0400480b61e04a578268262a08780000e0078f803784c75df31b564661d5a14766c55d8b1477ac680003d3562853e86b2145048580a286314a0a4427e6849e9a00005109d30e88e314a23451e4d0c21cb10972bc130a000427c6f94501c4ed103ad624ead0a0a36120005275207acb5871ad2008c4a191227e396329008a211db015669806a6613897005de42f5768c580014407a4e9969ad13e37cbb802008c40e58052b05d86017914801c00c1315043c0032c1a60001ef1e148020388c20185d4a71713765bc8a48f60d21d80c85266e2810b8203ae000a5c60536f81adbc044278010a10b96c822b761b11ec609731805ed5cab2330ef98dbb662eed18b0a3612ead0a0001481c4bc176180030ba9b22e26c4b79b02f6ae4001782e45da3d8c100427c110a10b96f40a5b208ae0499b761b1210a647b29028d84bb462cead0a2b2330000520712e63005fa752de9ccb72795529dd5407028362c18d890316744b5842d2d3c7f1774f21ace8a7c38ad2173452352e1c4137f038e2459394072e3032b8a042e080eab119ae000a44d498c68bdb111f770c82dbb0697146e5d008372050dc60536f81adbc044c54e7c1e285054cd09e004428038a1020d2cc04c62393088d4c00e32f87a1091872d807c4e34ac98fd3225a6c806931e1a1070943164320100200316d4b94252a5034a0aed261954843f5192b284008a0f4fa834e652324a82d0a907180d84801ad035190894b8232cb06990d42ec60d30091468fc6f80700243c00213011d4c02f1f0064f411c50302ac8cc3bb632ecd8abbd634f217abc0638ef98dbb662eed18b0a36120001e9ab698290a18bf0185d4551770c25c477c860772483b16f47c1a8031734525e4f287117e1b480a793c69dcf12752de9ccb757e2cb6744b27c38ae080eb7f038de4322b12e0ddc22b8a042e380f5be1416ec435b50d16cc2e5c61797281e0a000530c184c703627c43b23130c9d144bb0e0c450f802008c6d1980521709c4775300ad8480464224cb069b420cf11c62b0f16602451c1315043c0000700345caba13011c7c0197b5721bc9d2b2330ed98bbb362aeb5893ab428ef98dbc263a28d8480007a6ac521436326b0838c00185c4601751845cc6096f17e5e4521773965ed5c80007a29196b104e49d13b2780e22fc061711805d4611731825bc5f9791485dce587024a9e4f1a773c49d4b7a732dd62c18d890316744b06b3a29f0e2b7f038e501cb8c0cae2810b8203aac466b800296ec1a5d008372050dc60536f81adbc0453188e09e004d2cc03263f4c447db4f1fc28434cb601f138d2d2e5074647b4c2235148d4cb20c4c590ca0e022c88beb1a2f6c50233120cc0112c20d0bf098a1c1e21906046c160850544590800e4f411a3f1bfd4c0290d42e6b40d4b8232c60d3450302d8480464224cb069b420cf11c62a0b4f842d0b211192c3c5980914704c5410f00001c00d172ae84c0471f0065ed5cab2330ecd8abc85eaf018e3be636ed98bbb462c28d84baf6260001e9ab698290a1d23,
0x114a4f9c183b35e86243851908450bc9e5b665c5bb84877ac69db317146c25591980001c13e5948f41ac4f16f2862ea4994f0d8018b700c0d6124baa212e2ceacb9deb123e1c0014b78089c701eb94288bc9e50de4e8bdab9f0e41d59198784c75da31600027cbb0702e49d4a080c2e20acb785190816a4309c0d8018358492ea88ec59dab123e5c0014b78089c101db7c0d4bc9e52f6ae43793af0e41d5919876cc5dda31600027cbb0702e49e49e80c2eacf4b8b392dece0bc9e52f6ae7c39070005d8381724e64941c27c04161d2927b0545cc560710b72604948e22adfc0e394072cb0e4b8e03cc88183800296ec1a5d00833309c5ca1453082edbc0442780117136e2840848207f2d807b162349e427a7709c9d426a730989fd5d78720eac8cc3b362af217abc263aef98dbb462c28d84800356291a59772348a19301b63004e6302797005c4f00214221add01c6fc166c30384f80813d82a0e216dca1880040124c0920d8448028e661e2cd960d3012464038018262a087800a2e55d09808e3e00d3984c4ea1353b84e4f213de131d768c5851b09766c55591984feaebc39070006ac5234b2eec588d0072165088699c2124248399b83e7c20d0ce21e0038f8030006ac523160124647300400800c89007003c7c01800356290bbb160d8020891278382a58c91920c8665c8e6000290d5b160100147306bb7a050500027020cc4f81790a1825c8136328a1930fe0d4018389cb6225dd960d361e2ce098a821e00003801a2e55d09808e3e00dda31656466051b090de4e8001ab1485dc360080064481e5cb03c2800138f0ec27c13c930c331c0dbc263aac8cc0a3612000d58a42ee1ad930fe04e278014c703628425b273892c049b1a43ec409310b0db0503641b12e4190c90d42ec3c59c1315043c0000700345caba13011c7c01bc263a28d84bad624000d58a497202002b161cc666c48180e094da6a4548e111b0185aa65fd3c96d4ea5ad3d87f06c026c9880b0e47c1c8846ae9ad3e1b9076036b425c65834d2481fb8c0a5c0014b78089c101db7c0d591030984175c6065b90285ca039ba0105bf81cb760d04f0021420425b00f2868741e8bf89c1ee321af47e22ba9805e3e00c9d8c689268959198766c5451b09790bd5e031c77cc6ddb317768c58001ab148c640431720c4f09fb4a1840fe418582ec50436006b160c4359d1b12061a78fe6966013e1c547e22a291a889c1ed588cd27c029a68472820f89e8238a0398d69000e23089da202862fca280eea601486a1765834d878b38262a08780000e0068b9574260238f80398417663027700052de022704076df035714086e3029718196e40a17280e6e80416fe072dd83413c0085081096c03c3793a564661d9b15146c25e42f5780c71df31b76cc5dda316784c74001ab148c640431720c0f45f8060da16435903b0c0e2ce8964f871558976694351b0a5e89e399a618127e394a280e7280e49da200de4e959198001d498cdd16fc0f4a10703591407300a2826909e9450005109d14227d13c7301363239a5c0178a211c4f0026982fc5090b14a41a6615565834c048a3e3e00dda316146c25e42f50000f4d594317e182420332ec031c00142ea1b8b98912e244cb78e9b781ae45a0e9062de3fa098fabde5c813b1c48ac3038b0418ec0167632399a92ed694351a312a6887f6288478ae94627a4d89692a24a466982fca110b27e448350060da406bf1654f87155897068419e238c52f2794d69000e2309960d301202dc388263e3d1bf81c62e03dbd825626189bc86462224dbb84561e04ae18bb97e632dd88696e042db8789661a6da86896212ed985c95e09a098a821e000a280e276883a9805e3e00cbdab9564661da3160de4e9ddb19766c55d7b1375ac49d5a140002901e9ab14242d14326036c6009cc60792e035dcb03d6f40a38f13ee0424d970ab6240c35b308d3423c5e,
0x1564661da316766c55d8b1475ec4fc39070009ec04247b124f41e1760d6014509ad2b00241b89a072265ad03768e1bcd615235606e6303c9661a45000213e28ae581e71e27ecb9e0076037a9805e3e0f5e131d75ec4c51b095646600027b8971781e0a40d6c98a7977004011881cb00a560bb0c02f2380038018262a08780065834f8f83df0e41c0027b01029038947038df82cdbb0696183fcb601ec587300400800d143260366a8a91ad2873181389e004284a2b802045dc1506c00c5e47000700202405c1315043c0071f07b6207d2b2330ecd8abc263a28d84f8720e1bc9d0004f6c3923b1927a29035070286030ba86e2e6244b78e991612a418582e28aa3e93070e209bf81c6f6095bc864b862eedd886b6e1e2da8682f6ae559198776c65d9b1575ec4dd6b120005e03806d2ece04509450655482234b0a4c592ecb706841c465ba0390642337e452c54b4172019614991752865bca0004008df440a7d0c600d145b910a5c5155830aec9858cb415cdec12d621aed2095db70ee0e004cb20de0dc1d34644ad681bb8a042d300d4c604f71814cb802e5e4700070020ec06f5300a02405c1315043c0071f07b13087c5104717c3e83d2109042a5541ee5dc153802056207d3b362aac8cc17b572ec58a3af626f098ebbe636ed18b78720e0013db0e48ec649e8a40e01b4d689f2860241caec06e26aada976a4b11ad17563e3d1581c5354548d69439823725f90513c008508bbb947aae20b2b84209c7307710275c304a924986460ec9141b81d80dea60178f83d8ae9422f87d07a42120854aa83dddeb1a776c6451b095646600027b61c91d8c93d1481b53e17528601c85a1620e38d088ca21210a128d1a4e3420b866626a9802004b0615c01a286f6095930b164258d8f962b6e1deb10d7aba35aad8d59641bc1c00968c8941b89a698069aa8536a63d5ad03700e0041d80dea601486a1701202e098a821e0038f83d8be1f41e908482152aa0f797005e63027564661d7b13784c75da3160009ed872476324f43689f97d300d69434ad1817913c48a0d80483927c8fd0603b01bd4c02f1f07ad300d4b802ed71394c861ef118f3b462c00036a7b61c5084fb196366b5a903c2749189f08c20c9760c8460084958a968b0a4c9be88162e1fedc885b0e1665a0ae6fe071a412bb760d08599789843e5b052278029a503227e37aa9095484059229612826aaad8d58ae8080380128a0392481f21a85c0480b8262a08780047e833a98054825538f83d564661d8b14766c540006d4f6c38a109f632c6cd6b520784e92303927c01c83a332129600030e00c438863196364280212543491ce6a3f3a7528fe55d1ac0e0048375b711c6293b4f00f48034e048d088b3550a6cb0699ac2a4024059ab1e2c3ceb57f202ddc22db331304c5410f0000ec0694501dd4c02f1f07b2e843ab2330ead0a3b662e0013d8a40da27e604af2004f8d78c8b665c657019564661d5a14000295bb0c824a5cd9df8720e000bb0704e6464641ae27d2b80c8a417d72c0f5bd028e3c3b38145524c779700185bca189f05372432dc70436ccb8b7b5f4e34c3b8b13cddc2406a00d1ec6086d0b25d511173325655595932d961865d835485e4f2bab428ac8cc17b572ef98d86f275e1c838002ec1c1bf27c4ee2f80200545c0248c90f00000d14007168c6009b26036c8438b1701ec542071f006c3d169aa2a46b4a2cc431b2e035cc6079304444b70212d4354b30d32c4258a00046bc5f3c0638ed18b3c263aef58d3b362aec58a3af626eb5890a3613eed6f2b2330000bc27cb90278b8dbcb942905f00a27a8949da2607a4ba2e1ac2828e09fa36286d68a280e076035a601a68e1bda28f26b40ddac1c8ea62f4001784f85c6584b298f2e6629ad28a9e01ea20274028a1b5927e8d49e9402828dca280e076035aa85369c093a98bd358548d59e49822225d0a014000adf81d,
0x161123581c815fcc5c1fb180c0c3cd9f1f0f4e3cf5388590df15e17601972cbadc458f6e15d979368d6d38b544ded2134b4222cac0281731585bca69750585c4159ac02b20d05c8e60b210c347b40a6bc52870090df88bb8b2086ac57b810f20246d9a905e69c171a505a68c1437619131d09cc061b2d185cae032ac8cc17b5726c5883c263aef58d3b1628ead0a00014a05459d172af04c5430e1d084c0410f00001c00c7a091c7c3d06a00c5d860b761900246d86d1241bc9d00014a1c0240d365a24b8fabd2ec304ba94e2e29813c96d4ea5ad3b96a4e6760389862e6530b791493262247935b26c12c490290a26c048db7021e5c59043562bdca8cd000294368922ecd84e52b00a06b00a9af4e7740f5ccd20c68c141a505a69c171a905f2b80c9ab15e6c5882b2330ead0a3c85ea00052b9519a388b88f30d8018358488f6305c08792f2794baa77716410d58af6ec3203793a0002943817618234d96955e3e00e6690601236de42f5000294d58af32aabd603194786a8669af15f6f0b9cb90f36c822b76190ac8cc3b462c00052b810f2030b9a762de8acbc9e52f6ae4003770e05d0bb1707003880306d1e61ac241700191ec609771b65d53bb8b2085cd3b16f4565e4f28711d2e04669ab1c4dd86406f2745ed5c80014a0246d8060da4d435a0691c4563e94a6447e1889ed84e23a0a06c20c46c859080e23a5c59046f036dbf1173563883793a000294049771b65c9a5118560140d601535e70add9e996c62cd182834a0b4d382e3520be57019362c4159198756851d9b15000294d537e22e799a2150560140d601535e45eda9e796036cd182834a0b4d382e3520be57019362c4159198756851d6b12000294d53781b601c8699d21230e0e1f363231e4289b0d80183591b702334d58e20e23a487800e3e1e83793a000294049772144188dac5b86b19a926d560141c3a0d358056459bd35e6518f9f6420d321119e21801c8484282e7b9891b58fc8225f2113460a0d282d34e0b8d482f95c065bd11b35638887800e3e1e959198362c41d5a14776c64000a50125dc851060d646c91b462a2ac0281ac02a6bce0db73d12c8c51a3050694169a705c6a417cae0326c5882b2330ead0a3af626000529aa6f446c0390d338424849073360008710a8364240306d26a1ad0548e22b20cdc3223f0c5cf942721b0683686f27400004870714dfcbb90b210491aba70560140d601535e46ee31749864dcd182834a0b4d382e3520be57019362c4159198756851df31b000294d538b208030b98912de3a641a0b8fabe5bf1e96f079edd172b68798bc9b4694461a2150684459580502ea0b0b882b358056421862ee8be3da0535e296580db96c62dbb0c83460a0d282d34e0b8d482f95c065c08cd356388bdab9564660d8b10756851d9b1575ac48000a50121c4749766c272958050358056e81eb35e3cdca1887049ba4c1be976412669066ec320d182834a0b4d382e3520be57019362c4159198756851e42f576cc5c000a50e01b4d51711e6335a69c3560140d601535e2bede1739721e4d182834a0b4d382e3520be57019362c4159198756851da316000294d538119a304b99480005e0bb47b182030b98ac2de144ba82c2e20ae470b890c0ee42033714085c101d700052e3029b7c0d6de02213c0085095800801001a2864c53c351432ee0a8389472f23800380101202e098a821e0038f83db103ea250908be1f41e908482152aa0f72f6ae55919877cc6ddb317768c5851b09f0e41c0027b61c91d8c93d14838007b161cc6a8a91ad2b12dc081770541c4a3bb362be1c838004f602123d8927a0f05206b00a284ac0b7b0c1fe4109162c974b900c20e230ba82c83211a4203362a741c0014aa2800b8b562de502de06b06c0253e8189720681c89969a895a48ae68e1bcbc8e0076037a9805e3e0f62509089843e5986996a1a9bf81cb76218bdab9,
0x12f20a0001ab2ec1b4388232785e22803a6fa205bd82506c025888fbb72216db8770720ca8c8f696810259062aa4111070116281198906648c54d0685f8302360b04282a22ca1a1d21001c1e8bf216858838e3416571088ca84a346948d2a4e3419087163e3d2608dc97e416e20b2b84209a6018710275c304ab1016a460ec9141ba4282c2e803109808076037a980521a85dc101db7c0d53e0204f61fd3b8cb6960b93a9414f24f4b9a29714086e30294e6466c38596fe072dd83496c03d8b0e600801001a2864c06e6302763004e5c01700e0040480b61e04a5782d8262a087800e3e00cb787913c00850945700052de05b0e206452815564661d8b1475ec4ddeb1a776c64bc8282f6ae451b09768c59e131d766c55df31b4feae9db3170006acbb06d2e01e50b10a00e844ae90911a41c365291a50642341524cc8438b15080c4449cc11b92d442cb1421710595b81036d03238813adf06cb7847d2312fc804b44350bb8e03d7285100400800d1432603731813b180272e00b809016c3c094af05b04c5410f00001c00f1f006ef58d3b1628eb5892b23301c40cbb462cf098e8003561b44f96f0f2030ba86e2e244e4584a8fe4c4360060d6140b9a29714086e30bc70407661830b7c281918982de8fa5d87084e239c701e63649483007b940f085a1698e06d0887e64e8a2900b600401084a5800a3998c01370e209bf81c62e03dbd8256f21925c06bb862eedd88696e042db878b6a1a05000213e0880380121a85c0480b61e04a5782d8262a087800e3e00cbc8282f6ae43793a0e20655919877cc6ddb317784c7452815768c59ddb19766c55d7b1375ac4851b090006acbb5bc0b6030ba8aa2e23be4303b9241d8bc8282f6ae40017671e5b9c19720d6140102793b89d4eba7b1f49f4eca772d563c9a5830af6248127f574001bd386700c65a6a720da1200390b21a42447c2613041ce042a106c881831a0e0c980dcc21792e8504c607971c10dbf03b72c0f38b170e0c1db8f47d23ca6c870a24350bb790c96d4340020080147331701f2dc08009016c3c094af05b04c5410f00001c00f1f006ef98dbb662ef098eab23301c40c8a502aecd8abad624000d58a10d65bc178204fa0e13d87f4ee32d3faba000c5da5a724f09d2c302e38cc881831a0e0c6009cc20bb2e843cb802e0205989e004c38788a104c01c00c1315043c005172ae84c0471f006ef98dbb662eed18b0a36122940abab428000d5caf05a794388190005e4141c66440c18c0139841765c01713c0098d1f514209a0f9f095c048d501961c02e098a80100b487800e3e0a1df31b768c5851b0914a055d5a140001c40c822b7a0504f0027024cc508269086ea570436985f8d61526845263d0d86ee116d982e2f0300bb819768c5959198146c2452815756850000713540640d34d3746b0a94852666ac093800292bcc4dbc0452e00b89e0042842e1781805dc0cb0e01704c5410f00002016f1f0502940aab2330ead0a3b462c28d848000e36cc170d88f6525bb84568610ed985c95e0985000213e106e883972a16e4c0f06c00a2b425c358549962da35600c0305e49207fa99392f0300bb819564661d5a14146c2452815790bd400071e3e0a0048393f80dd6e44705d52c16a3f43cc44499aa2a46b421b422931e86c37708b2c425db30b92bc130a000427c20dd1072e542dc981e0d801430f1675a12e5172af04c5432c1a684c0410f00001c0083d1480ec0694501c9240ff532725e0601770322940aab2330eb5893ab42828d84bc85ea00038808e3c0b46293b21c000a230e88e0b90d24739a0018723ea960b40483730a0e50203d1480ec06f532725e060177033190140a502a00038d696c00a11893f35e4ed2b94501c50d0e83d149d4c9c9781805dc0c8a502a00038c6405051d3d0e10128bc528150001c4bb81900800d1400545cc9830b211dac547510f00001c00c92,
0x1626ecd8abc263aef98dbb662eed18b27f575e1c838003564244f8460b56240c380028d342b5bc0d755439c850c12e409b194b01b0890050cc0d804b1701ec4c3103d2172dc084b30d201c0083b01bd4c02809016c3c094af05b04c5410f001c7c01a7c0409ec1527509a9dc272730989e42797605f058210390b6ac8cc3b462c2940abb362aebd89a7f575e1c83871032000d590948e2843c818b10169a6a397000509e87d482592de06b8bc26ab112f90a1825c8136b41558ca58b2c2e80286671c0781b00962618836006b940f01e90b9661a4358fe9261845000264e4704f82798e54c9d8a647e83003801076037a9805e3e00d8781295e0b53e0204f60a93a84d4ee1393984c4f213cbb02f82c1088386c82a22c1c85b564661da3160de4e838819784c745281575ec4c51b094feaebc39070006ac8494248c1c41389e00531ca98a102091c224b601ec582d94343a0f46a44f10954c1975300bc7c01b4b2345d8179070d905445bc263a28d848a502aecd8a8003564241c85b44e4ed1335a0aad54663452cf6585d5911b560503b8e03ce24593790c97281e5c54256d4340a000427c0bc930c331c0dcb9026c9c41b194b00080206c224014730070020ec0694501c02405b0f0252bc16c1315043c0027c0409ec1527509a9dc272730989e427c2b11e50d0e83d1a913c4234b2345d817f5300bc7c0193d0b6ac8cc3c263aef58d3ad62428d848a502aed18b27f575e1c83871032000d5909072c582d8021421e04f817b6c0965c8136f415d8ca580d8448028e662e1112305bb0418da30998942400380101202d8781295e0b6098a821e0013e0204f60a93a84d4ee1393984c4f213ea98322868741e8d489e211a591a2ec0bfa9805e3e00c51b0914a055d7b13768c59591984feaebc39070e2064001ab2120e49e85b0ae1b00337b04a1ac7f5b70f0c9c8e0a000531ca989f35c02405b0f0252bc16c1315043c0071f0065d8179070d90544586f2741c40cab23302940abaf62628d84800356424a113db069182d81648e1cd22872aa81d12093c8a208c9e00a28226c9d89227e1ed2189589e212a98320700241b87969c0c6c5075704075ad055b7c282cb09f9761c1c701e698061a58386365eae503c4f8082918c998e06d3d920420045938836329610685f85623c8400741e57905a802164348388ea547de13098004012c38b700a3991fa1e6440c0a1a1d6fe0718b80f62224e610bc07a42edd88696e0425884b1400084f829b8e085c58b84ee64a478ac904244b900c2de0bcba82c2e20ad3c8f94ea3e242033b10124350060da1c5c0014b7816d3991900e00509808076034a280e49207fa980521a85c0480b61e04a5782d8262a087800e3e00d5919876cc5de131d4feae85281577cc6dd9b1575ac4851b09f0e41c388192f20a0bdab90de4e8001ab2ec0bc39a4602d5503a245438904c8c5107c9240f800ea40f11f31869a0e5211411362c6b10d748c29a2f8e7001c78a110964cd6c1c93b1248e5238734826409d87c27a08eaa05627c56e290fc8a00e8a280e286874007520788f98c34d69e0dc3c835b7e0744f0027060ec5082f90e145db31756466051b0914a054001ab0d65bc1780906e2681c92d8be39e2c1102740289f8c22820f89e8238a09a9aa8ccb22369c48b2b8a3726007164034a9415d2868750821607a2fc8500720e2308484283211a0b86662a1018986296a216598776b4155a6018b70206db025b2c2eac405a6f8365bd22a9263be4282b9006d8b80796960b93e0204ea5053c93d4f61fd3b8cb2e68a6c38596fe072dd83496c03d8b0e600801001a2871c0799301b7140858c013b9428a63027b8c0a65c01713c0085094500e0041d80d28a03ba980521a85c0480b61e04a5782d8262a087800e3e00d39919700052de05b14a0555919877ac69d8b1475ec4c388194feae9d9b15784c75df31b768c5851b09,
0x1f0e41c002752ee1342678720e0013997709888c38819f0e41c002792ea2911178720e0013b975144887c39070009d4ba8a13241c40cf8720e0013b973140cf3c39070009d4b989b082f217a800ba027c20938790bd4004cc13e2681e3c263a00050cc6b940f0513c263a002e509f12609de131d0013184f827142f018e000b9027c4930e780c70004c413e23c5e3be63600050dc698423414bbe636002e309f052175df31b0013084f85d424ef58d0001437144588877ac68000a19822206e3bd6340004fdc598221c5dbbb63200050dc310c415ddb1900027ee1cbf10a281db3170002865d5be1060d5db3170016f84f83510eed98b80097427c4106b768c58000a19716f035822768c58005bc13e0880bbb462c0025c09f02e219d9b15000286dd881020ecd8a8001432dc08034766c540009f96f6ec1a30a762c50000a1b721e4353b162800050cb50d4215d8b1400027e5adb90f01e1d7b13000286db8770d2ebd898001432cc3487775ec4c0009f9676dc3886875ac48000a1b6a1a025bad62400050cb1096841d6b1200027e58db50e0171d5a14000286d985c04cead0a0001432bc1303956466000394ba20e40f2b2330001c75cb03c19559198000e32e4865042ac8cc00071571c108b2564660005c47121b0412b2330002e13870c807559198000e0adf81d028ac8cc0007016f40a01c564660005ba6fe07040ab2330002dc37d0c4095591980016d9bd8250c8ac8cc000b68de423045564660005b26ee1141027f5740013c2724ec9d13d27c040030bdab92f20a0001722e05d8ba16e01800852815146c240009e140008030710321bc9d0000d81a803016482a4522961486256a79ffab6356a98320700241b8400760352481f6964681e90b47e8798889396212fa98056a648ac793470e20ae18bb68e18ec18570d84498b80f96e0400480b61e04a5782d8262a087800e3e00dbd825b6e1e13e0204f60a93a84d4ee1393984c4f213cbb02f4feaebc39070e20655919875ec4c52815766c55ddb1975ac48001ab1429182015a4180468e9ef41e8c908a344162260c08c20c01c858a74840589d23948a1c920854aa81589ea25698062c405a700052de06b90a1825c81363216d098080760352481f21a85c8484662a1025a86a2868741e90b47e8798889396212fa9805004010028e600e005a3863b0615c3611262e03e5b81001202d8781295e0b6098a821e0038f8036f6096db8784f80813d82a4ea1353b84e4e61313c84f2ec0bd59198768c593fabaf0e41c3881975ec4c52815766c55d6b12762c50001ab1429181b8400144fd3594149cd58404521f96489b34e062e281093d0fb6284e5c61784ed1345e134e080ec8f1dd30c1835a0ab6f8503231316585d4871572ec3842711ce380f31b24a41803dca07842d0b4930c331c0da110fcc9d1452016c0ec0694501c4350bb4b2344242314343a0f485f5300a008020051cc01c00b452cf6050386c224c5c07cb702002405b0f0252bc16c1315043c0071f006de4325b50d09f01027b0549d426a7709c9cc2627909e5d817ab2330ef98dbb662ef098ea7f575e1c83871032eb5890a502aecd8a8003562841bb190b61c4a1a1d48e1e41e90b1400084f846ea60178f80314a05451b090006ac84846030d341d5880931441186a00c4f0bc06d0b0c447db7d102dec12b7f0394647b5b910b6dc3b8360136ec1a20e0232d0204b20c40f45fc8207f2d8079731585bc28a110fc5c415b1408cc48333163892388ac863794809448418e0112c326036e2810b22060e080eb1a0e0e000a31802731813dc60533082edbe06b2e843dbc0452e00b80700284c0403b01bd4c0290d42f61c8fa7c0409ec1527509a9dc272730989e427b4b2345d817c1811b07461a0b31c8342f809016c3c094af05b04c5410f001c7c019070d90544590b475058210390b61bc9d0710322940aab2330ec58a3af,
0x1974209ab036984175ad03798c09ca1a1d47e8312481328a0381d80dea603cd600500027c1c83c48cd281781648a1c92085447e83124813ea603c002464855541681c6fc166dd834b0c0e25b0523580140009f4fa1b5a581f5f8df4314801d56e43c3144bb610b4cb415c41ce0348256c5c6c44c21edfc0e13c0156ec1a13b2236181c4b60a5168c134a0645050d93f1bd57c8ed5212a9080b2450e55500d80400800d1430f166024e32412a8c9830b221dcc685597315ac60301710572483b48e1712181dc9017321019b800296f01138203b6f81ab5606d3082eb8a04371814b8c0cb7204938e03d7284994343a8fd0600700304c5410f00145caba13011c7c3d1ac00a5140775301e9240980013e0e41e2464fa5dc3581b0be8300890800e83c4a10b42d47c5a9071c682cae211194c5c6c4251a34a4695271a0dfc0e3211dac7c75dbb06923507c8b41d6181c4b60a4e24363870c8d2935dc510f70c4293e015640664c00a7638914be1ea4ec3e3541acd486ac52259570ea55a2c355c5814107c4f411a4402d1403a2433a4d300d4b802ed38124ba104d581b4c20ba50d0ea3f4185c41597315b2405cb8c0cb720492412a84350b80400800d1430f16704c545172ae84c043260c32483b38e03d7284980938cc887748e170e2810dc6052c6030484066e000a5bc044c6855c86076e080edbe06a43c00007003c7c3d1ac00a0ec0694501c92409f5301e0004f8390789193e9770d75500d81fea603c0024902603ba980f0005140700dea603c0003b01a294d6005000abc090bd3580140075301e31cd58030006b0028db2761f09e8238a44b228074aae2c2aa8724880592095447e83123844486256a98320700241b95b2868749fa6b07a979ab08069c0c5b0096698062c909eb141d6ce103b10124350060da161bf81cb760d24103f96c03d8b0e100801001a287280e59301b718195c50216440c1c101d7000518c013ba010663027b9024ae3029984176df035b7808a5c01713c00850840b0e47d3e0206963993d82a4f213d3b84e4ea1353984c2ec0bc0480b61e04a5782d49207ca280e076036098a8ea60148780000e0078f8030006ac0185ab12061c001469a15ade06baaa1ce4286097204d8c85b06c0241c88448c100360e262e03c1e8dc96e0401d80dea60140480b61e04a5782d8262a087800e3e00d3e0204f60a93a84d4ee1393984c4f213cbb02f0006ac508400144f44813b220504d513f0f712c4cc5925b15d0144f1085140734b1cc50d0e83d1b9d4c02b5324563c9a3870c970c433551996446d3890d971445b470c760c2b86c1c4c5c07cb702002405b0f0252bc16c1315043c0071f006dec12db70ee9f01027b0549d426a7709c9cc2627909e5d8178003562841c8841c02940a8004f6c398ca4727a054a78a502a0013db260d60f225c5e050514bc8280e20640006d2ec285c08192002940a80013e1b657a7b9803c08c871032000bb2731de2f8388190005d9bf27c4ee2f8a08710320004f9762e49d47493d0e20640009f2ec5c93c8e82342940a8003565dda58e62242940a800356020bbb160d8388730a502a000d580800ac587090b14a054001ab1420f46e2530e206400586e3cc5d91cc3b8ec65c0a46274df81e27d278509c1b8d1b694838819000e05c79706fc5c98bd871b08a838819000de9c09711a88a438819000df9c597319a6fc38819000c4050a4628400cb88c82a42940a8003546b063a3e0e20640037871e5bc62b582f20a00027cea45d53d83948e504613572f20a000173ea49f0a08c14705e4140002e3d493e1411808dcbc8280005bfa927c2822fd1b179050000b8f524f84fc5e2352f20a00016fea49f09f8bb2805e4140002dfd489ea7c164d54bc8280009f01cf5248e5bd3d93b15ed13ddade000abcd68a50541c40cf8720e0013d97705413fc39070009e4bb84f09de1c838004ee5dc2704d,
0x10460e53b84e2ec08c0003907827d3e06d0462b4b90309202e5c6065b902480009f4f81ac13a4021442615ad98343380404164c2c58c073ac435eaa0748be1f62882364258c9e00a63e58aae8d62769e2ad8d56aa14da98f598221e5f885b881b2e1064710369c3134b20ab6c71dc4f00813d82f62e1109fa6baa60c9a585296e0d2dd01cb244d8a08c16fc3353b8a04ea26e478ac2e40b9a601a97005da7024974209ab036984175c5021b8c0a5ad03798c09ca1a1d21e0038f8dd48c06d398ef28a0381d80d358017a980f00027c1c83c4f85d83682321907cbd90800ec6c261071c642c36c251a306c4b80400800d1430f1664350b80700304c5410f00145caba130100038f31663cc818cb2701010408a0d2be83caf2111934b96bd2a3ef488bd20b42a00802107380c3c5990d42e0242000545cc54b432155d614995911b4df4313890d96e43c5c510ec9858b1a2c12d0574c00a75886bd56258d20efb544f117c73c530f84e80513d05e8fcead5e532c8957b4c0352e00bb4e0492e84135a06f3181394343a01c00c1315043c005172ae84c0471f1ba9180d9ac00a0ec0694501dd4c0780013e0e41e06d28164c9f3164f60bc8490b2850686741f2f8000873166360242010921642a0d0ce83a33c040b361c0558c073aa81d22882300e006098a821e0028b9574260238f8dd000d341ca4762c9ec9e82f31e4f00523e0805046013f1785c00617505c4ec2096f05e9d474a791d0e2810dc605250d0ea460369cc77f5301e5140700013e0e41e27c2ec1b4b902e00800c4c00512f09c86c1a0da4282631705d61c2cb22530dfc0e55e3056ec1a45b28d2d82913e014d291393d02a02405b0f39cc84b1d4b5bac7cb155d1acd0c21d5b1aad5429caf1e0d4c7acc110f2fc42b1a242504615c40d9708323182409e81038813ae182558a1396202d2771452307648a0dd21c55485058e000a5bc044e080edbe06ad581b4c20ba50d0e80700304c5410f001c7c6ea460366b00294501dd4c0780013e0e41e27c4e41b53c2742745d41705f21001d0601120e38d0595c4223290789484a346948d2a4e3428f8b50084940380142602086a1701202e098a821e0000071e632c6d8f32061cc588504c13b230763890d85d0065c510e5c4204c00a68fc9db544f0d38124ba1046b002f5301e0ec0680013e0f13e1760da5c8b713b0820813d8af4ee5b09d00ab244d89f8bb2822fc9e8b291e537a980f28a0380038b07250923a7c4e41b53c2742de0bc7934444d2c43813a0156d02313f1765045f93d164de06296e0185d420971080c5c1727a0409d474a791d09cc779770729dc65d870b21b00306b0609f40d97319adfc0e5bb0692d82934a05e8fd0638a04371814b5a06f31813b8e03d7284994343a6b00283b01a5140775301e0004f8390789180d90921642a0d0ce83a33c040b361c4f89da786aa14da98f598221e5f885b881b2e10646344858c120710275c304ab14272c405a9183b24506e90e2aa4282c700052de02269c0925d082704076df035286874039f18262a087800a2e55d09808e3e0f4d6005076037a980f00027c1e2460da9ed8b1750820289d9df27a895a48ae68e1be5a8789661c6dc062b6c095be0d92823009f8bc6f4352401b669806a5c017700052de02269c0925d082286874a280e076034d6005ea603c0009f0788f93e06d2e21001027b0549e427a7509a9cc260004f89d8bb8390545d80627a0409dcb62735545bc289750585c415a791f29d47c59213d6283ac8607721019d88092e000a5bc044e080edbe06ae2810dc60520004f9724f81ac180502de144bb81b90c0ec350060da07dc101db7c0d5c701eb9424cb98cd6fe072dd83496c149a502f714086e30293580140009f0720f12327d0360592096448a2c2b10d7aac4b22f8e78a61f09d00a2820f89e8238a01d2aa82d4862549fa6baa60c9a601a97005da7024,
0x16ae4f5203270109180283705e4288510983a33e0d0ce000c64873160120b80513f1764f45914501dd4c078002849f0a013a2de0480616f17e5cc60f5301e000b81764f85d0a080b0409dc5f27b2409f40c2791f29d47c5880921a80306d0329cc77977016e000a5bc0d72e40d34d0066b0028a0004dfc0e000078c600185a0d801ac48180d60cd3e03990a1813b84e700052de06b97206850002358014003186985dc0583a8a20f81b0092800b81ca2727600c9ea252868741d80d696041aa82b28a039a3823ea603c0003c630d34018394ee138bb0304fa156cb1e164cb618f2d285631211a3d61c02c8300721a4fc0402f2e6335c5021b8c234848a621629d210169860d92387348a1c92085471c079c101d6ae3feaa056b940f2df08306c026638379760901c92947e4edada2669e9e22d911890318a1a1d8262a087800e3e1780397970e0a55781235600dbf81c140009248133580141d80d68a07fa980f6aa0ac0003c630d349d8032021b00357e3ac1ac2827a3265bc62b770366ac01aaf024de411000285c79c1b8f48c5c9879760602703600690e2aac59210d6140ba00c4f464cbb82f6287bcb88c86228928e15a6368cc010044180440292741e8c908a344162260e0a98302308300761e2cc86a178262a087800a2e55d098082de314858a721229b8f85e00e5e4b98cd714086e308d9860d9ab8ff8b6444d580355e048500026fe070d60056f2088001426304ec1bb8371e9192180805e018368d90d60ee400ea90e2adbe827000e0d8d3152ee0bc39a464735502b2413208fc450360124f80503944e50d0e93d44bd4c0783b01a5140734b020d5415b470460001e31869a5009d02e0d9714178007120b4299ac00b304170006aa0ac325c305a001c38290396ec158006fe070291ac00b2dc08000696040315b9052001be82715c6b002cb504e001a482604b6dc130006f6094379ac00b2cc1180068e08c235b5044001bc8221e46b002cb103e001a281f08b6cc0d8006ee06c219ac00b2bc0b80068605c458a0004002e282f110280010009820b8430a0004002e182d10228001000b760ac080a00040025b8100f228001000b720a4350a00040025a8270ee28001000b6e098348a0004002598230d028001000b6a088258a00040025881f0b828001000b6606c130a00040025781700427c0b800140008a313e2b71687f83601250d0e83d03e0e40db5606cd381234c0353082ecba1052e00b94501c0ec06f5301e6b00280013e05c69809147c7c2f14235801cbc93f1cacb46fb194bd1749745108e4ed1034c0352e00bb5839131047b602ad3304d14501c6b002f5301e0004f83d03e4752102d48e1ceaf182aa81d18ca5e8b660e2884707806da601a97005dab036984175b0156998268a280e3580140009f07206c3690a00f06c4b907380c5c1190908505c3331304e01002003450c3c5990d42e024e33260c2c887731a156c60301760185bc2897315a5d4161710572483b48e1712181dc901732101986a00c1b40fd172af04c5421301043c00007003c7c6ea46036e000a5bc044e080edbe06ae2810dc6052e3032dc8124e380f5ca1260004f83907806c0e37e16f6ec1a5860712d82934a0655482248207e9180da7c0465d8061750585c415c84066e000a5bc0445bc28c86076e080edbe06a5cc56c901721a80306d03ee3032dc81246b00280013e0e41e317046095bd209b6e1c6c10639641bda31ffa9ca4a3f14b48c06d3e0232ec030ba82c2e20ae42033700052de0222de1464303b704076df0352e62b6480b90d40183681f718196e40923580140009f0720f18982704ade82bdb70e360831cb20ded191293c44e4ed3c35504ed2c0fb4c0352e00bb4e0492e84114343a9f0119ac00a0ec0694501dd4c0780013e0e41e06d03e1b1c40dab8a21ec80cc98014cd600500027d3e86d6aa09c1186c00c1ac1380013e0e41e27c,
0x10245dc141711796f841a7d0292ec1234f1fb55cb031b008c980197319ae2810dc611b30c1b246472d5d35a3f1144f80513b02a9042a14107d5502b4500740d8048390264f512b4c01650d0eb87053d4c078a00046b002b7f038d2c0803b01a514073470460001e0020c25d80cc92174e002406c00c1ac4fa732cd65c2ad8123c9f003b8e03d7281e4c706ed6c97d63162c6001a464728fc4513e0145041f4500744f512a410a95502b34c0160d8048390264ec0a94343a28001387052dec12b4503e6b002f5301e0ec06b4704651407000078c980189fb2e780350064f40803684a4f22913a8a19141b93b8be4e63bcba00c2ee0a0b88bc2e6335c5021b8c236618366ae9acb78c571c07ae503c98e0ddad92fac62c52323947e2289f00a2820fa2803a27a89520854aa8159a600b276054a1a1d06c0241c81370e0a5bf81cea603dbc822140008d6005076035a382328a039a58100000f19327c00e1f908011a404a10685f83a30c8400741e2508586da3e2d60d8974168540200420e70001a2821a85d878b30120b98c0038262a08780000e7c58b844aa65fe2707ba2e55d09808e3e3752323947e2289f00a2820fa2803a27a89520854aa8159a600b06c0241c813276054a1a1dea603c1d80d68e08ca280e6960400003c636c9c02041012101908ed21e0024689de3e1e99306163e3ad8b83f9242ea4584a906160360060d61d58d014b2e156c58314f80a0bb01571c079c101db940f2df08398e0de5d8246b6899a7a7863000da600b7120b5c38296fe07050002358015a281f076035aa82b0000f09d815090e040c86c00c1ac282731dec6001b4c016e080edbe1072ec1234f4f05bc62b8e03d7281e4c706ed6d1317319ae2810dc611b30c1b3571ff16c888360120e409b87052dec128a0004dfc0e1ac00a0ec06b79044d140fb550560001e13b2ec0540c977156e00814860541b00306b0eb62c18d883b2e080edbe1072ec120a00046b00280069ad398d27d0283189d2278924a4a1a1d27a895a600b696041aa82b28a039a281f076035a3823ea603c0003c07204c4813c44f12c4c8380120dc0593b02a50d0eb4b020d541594501cd1c1183b01bd4c07800078d30058164825512191d48e581228b0abc80eab0fd47e87988a598fa4c1a702a90e2ad8d84c63e3ae4584a6ac0b2478ee6462621388e20c01c85a164221fa900b621296086a1700401002a2e6423b64689d62a3aa408d90120b887800e3e1e98b83f9061618c00300e2d1879b38f6bccbb0190d801835849b120613e0264f602dc0014b781ae5c81a49204c50002358015bb81b6fe071be8277120b5c3829ea603dbc8220000f1a6037016085c5936b8c236c98809860d8500023580140027d0db239ab02c03ae0c4e5be10762c18cbb048280011ac00a0013e86d90cd38150490d401ac48260da064bb828140008003814f49f0130394ee1380027c2ee0a01027717c9cc77a751f09e47cb7f0380013d27cb125d81302c9080ccba00b0d40193e8180da066c40fa2ee0a98c0032e2351c0014b781ae5c81a276054500026f6094d60050000f1a627b016059229d448e3dd219d2482a4eaeaeeaaabaaa8a0006c0241c92947e4ee2c1108a0392261a38903198c00349204daa82b6920981d80d68a07fa980f0000f1a613b02a0241c89906e0bc020040068a12381561e2cc0482e64c0a12093c8be1f6250902780289fa6b6ac0da6108d62e1fee3821b0e2ddc58cd904244b900c2de048a1a1d63000c038018262a087800a2e55d09808e3e0f4a080b076035a3823ea603ca280e696040d6005140009bf81c0000f0b81760d69f0ba27b27402c08a116a68342f90800e82d0a907380c6890d8a0eae080edbe1072ec1234f1fb55c5824402c90c8ea3f3ab5790190d42ec3c59c1315043c0000700345caba1301042ccbf1f07a83c4a51f16a280011ac00a924098002841ad3db16,
0x8b361c0140380101200a09800a2e00c000002ae84c01800a2e00c5410f00000209800011c7c0200042600c0071f00800087800003c7c0200000e0045183c00450801800012009991420060038f8044904ec0194501d1280313d008000a10033411180200027a010953470460f001000894018a275301ed0c0bb4503e0f00100061c01433b4302e0f00100088c0111075301e0f00100027600c0306d0941ac1dc8a0dd21c55174018e080e96f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_7 : List (List Nat) := enc2 4 4 (rowFun 4 f_7) (List.range 16)

def c_Kw_7 : List Nat := [
0x1000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000144000000000000000000000000000013c0000000000000000000000000000d00000000000000143800000000130000000000000050c000000000000000000000000000000000000000000001e80000000000000000000a140017c02c000eb800508a0c00282000000151d6000000ea800000a04000000004000000000000000000000000000000f200000000000000000005000000003f00000000000000000000004fe0004927e4fa0013e0004f60013d0000009e400000000750e99d23a200000000000000000000000000000000000000000000000000000005ec00278000000e80000000000000000000000000000000bd0670002a80017900073c000002680013b8004ec000000001529d47fa742f0000000000000000000000000000000000000001770009cce70000009c8001cd07c7302c0784e235d380000685d82b9334de2a000000000001371cb00000000175000000990004da000000004d8000000fe0004c400000000000000002e89ad35000394724e41c70009a4002684ce99932800000000000000000000000000000000000000000000d60000013200000000000000000000000000003f5319c64c49840026038a000e225f4bc00053a5d2600000000000000000000000000000000004bce1a5c0005cc0025b0cc1952d0914b200012a580005c800000000708000000000000000000000000000000000000d54ae958002554a8000e08000000000000000094d292514a000000000000000000000000000000049e938e024d000000000000000012612e496928002491a80000000014c00000000000001242470000007e000000000000562e25c0df80025a190b7a4600000000000000000df245488000001bd000000960002dc4acde1bb0004a80016d03e5b0948000000000000000000000000000000000000000000000000000000000000000000000000012180000013921128000000000000000000000000000120800000000000000000000000c00011000000000000000900000002a8001a600069000000000001270349003b80024c000000000006e800000000000dc8000000000000011e0000003a000344b596a2d213400063000494058fb0521d91f8d047c0011e88e02233c469b82d03391e167000000000cd476330000000000000000000032c26000000000000001f40000000014a0711d0f9194000000002480000008c0586dc7c1661ee3247b0f50008e40006236c8e11ba3646a00000000000000000000000000000000000000000000000000000000011a233000000b292300000000000000001190000000011880000022c00122000184001b50006d0909b33648c000000000000b21b11908bc000000000000022e000000000000000011680045858c7a22b2402280016245431c449611485807980000057c3a8a3452289142270000000015e000000001b00000000000000047c000001e40000000044c894aea240000003a0000005707885435e318d711e00088c00222442880d68000000000000000000000000000000000000000010f800000000780a1000000000000000000000043c6b10e8c54382200000000086cd58ef434000002191408610ba160000000000000000000000000000d5215000180000c43520a0618182b6000d41a7184090770c100000000000000850ad0000000000000034c000000004268480021113e0000015923a5608e1570000008d9a5348000000000000000000000000000000420558d189e00083c00000000001070ed2aa3000000041a688000002a83b0000000000010620b342000001a00002743984b0a6078a999f1d61284e0390000000019e2340000020a33a8240019c4105485f8000004647511833609c080170320480480800801c0280e,
0x117c0000000000000000000000c3c00000000000000000000000000000000000000000000000002a20000000000000000000000c380030d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c32e000000000000000000000000000000000000000000000000000000054000000000000000000000000000000000000000000000000000000003920529e5385ea0400000101996616c28ca9940000018480061000000000000000000000000000020232653583b0617800000000000000000000000cd82b04606c0980b000004540000000000000000000000000005febf97e8005f8bec002fa00000000000000000000003242ed7caf85eebd8218ba1d22e4742f55e880579af2400bc4001ff32200000000000000000230921202104122839c730e510e5305c2f03fc7f400000000000001903f87ecfd1131c838c389f916ebbca5aee006bb40a80031e3881c1125d8bac8880d5d4ba574000000b9d732e55c8000002e3026008050000005280300101e0000001b5c400170800000000000000000000000000000000000000000002e0000000000000000016f800000000000005bc00000000000000002dd00000000000000b7000000000000002db00000000000000b6800000000000002d95b0000000005ae0016b0000000016aad400000000000000b4c00000000b4968800000001681f859eb3966acc10c000002cb0000000014910a00000000000000000000000000000000000000000000000002ca000000880000000004d8e100000000000000000002c9590000000001c00000000016c0c84d000000b1c0000000017c1b80021e0000005e0621c0000003ee00000000000000000003ec1bc000002900000000016a0741b000000210000000000880a000060000000b404211c00000000b180000058a51c870000000006f80000020c232c400000000099000000410401660000000005eb0c0009807ab080000010200000000582379600003ea0000000000000000000000000000000000000000000000000000000000a300057e0015f145000000000000000000000057aaf0000000dc00000000100174c70000004340018d000aecfa0005740000005c1647cc001f200000000000000ae4000000007c400000162000f80000004304bab80000b95b89600016c4a8000fe0015b02d0787bcf710b00000000000288428000000000015a800000424a1ab4000630001ed000000580943d8000f5800126acc001422100015905206a000000005625055800000000000000000000000000000000000000000000000000000002af0000006e800000001571070000000000000000000000000ab400000280ab1558003161f800000000629552a9550a9c9f8003120015306d1b8a94002a400000000000000000000000000000000027ca8d510003102bc2d0000002b950aa00001f41029f1b661d4f03b08a418001ea53a000000003d26180000000000000000000000f40000000000029c000a6c828da3ce0000000030aa68001e6000000001043ca0000000015a000f20000000000000000000000000000000000000000000000000000000299000a606ca973c6000c21e252c0000000000000000000000a540013d3c2a50f00003be40c00293000a4948800000409481de278000000ac51e0000028e3ba000000000000014680000077146000306000000003b660836051276768c09800001f03597f0561649d06a0f600000139000000000000004e0000000007654580051400000000000000ec17e000a24be937000000000000d24d86c000000000808ab0000009a8000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189207622c400000000000000000000001030000000000000000000000000000000000000000000000000045ccd19900000000000000000000000006600000000000000000000000000000000000000000000000116]

noncomputable def c_K_7 : List Nat := unpack 11 c_Kw_7

def c_P_7 : List Nat := [
0x1392018359ea0da7be3e95c90c8ad889d7634a2e0a0be83e2703794a0001c1bcb822ee41c049c802c83cfda0d3f482cfca1300a0038f21021a71c8920e02c0243420d1c682c7141323084c02800e3c8418710b29801c8591a212690839a386278c0100d00aa41968616426ce4c8dd91a630360060d61448698f8f64000494ca50920bb0112ea6b9c488f982264b99b02e26b5c188e9761b8b799270218a5c8352f26453c9d34ee7493a9d14e6742ce9c672a4a66688570c49a5f10e6fc2365b02f6f432a590de6f0292580980e21c45203200e03887800a6893d098050de528bd99356466bdda9975ab35d7ace766b41ddad4790ac9da2d176cb49de2d50006bdbbf1e4224000306d3181ac28c8c3651ecd706f294001bb8707105d4d70060da2543585190828e3d8c50de528003770e0e00b99b000c1b4f786b0a32188fc7b35a1bca50006ee1c1c117135a018368950d6146420f28f64743794a000ddc383802de6481327d3229ec5d27f4fde1c880000e09c93a2764f05e4c8807216460848e920e45e090d721a63c0200d0125300190061c14c0380e21e0028b96d0006bf8f2118f65dc800060d67c4368959166c2420c663e7758c05084454e0e84a21801c8394c21264885a010e21c5c08629720d5c312697c438520324164ae8c9bc41a90e8d9bd41e18e8f92c0de529ddad456466bdda99768b44001af21c844bb80929801c8695320e53084992216806119dd01003401900a2e5b50801641e94906a51416940028aca6893d9686163c6c18b0a26244798815c61c14cbb0112f2a010980521e0000380ee3e9fd3c9c94ee7213a9c74e6718ba9ae2e6314b89ad2de4764cabf9147c64110a8fc62e3e1eaafcac63d0510d401836ac02f664c3794a000ddc383796f6dfdc3b94b3a7180390b09241ca610932506cbf00801a00c8010d3f745c9500701c43c00000e3cc3d8b80441483107a5200e424ce10729905cec00801a00c8010d3f442c71d1737601c0710f0000038f30f6260110520d4a275e0a0be01003483007006400869f9216388849f8a2e6e80380e21e0000071e61ec440220b4a005908a5241e94506a5041693c00212a6893c1327d3229ec5d27338c9d4e3a773909e4e4a7f4fde1c880000e15fcbca803229f0131780229ec7097706fe1c8827f4fc5ecc98000e05b8b81722e89c93a2764f1c7d3f99a562c1157b0355ac0955b01552c0153aff35cc195aaccf76a67c3910000ac8cd2e5f0e4400027f4fcb93c39100005ecc9ae3f0e4400006f294060d48f634ec24d299434664e5702e14800c5085d13e086e1285b7aa095619a556a0154a7f54e9f957aec35605158aed35a00b8f00c566bb8d794aea4440d8acb7567dc51ac2776b51da2d156ab3000787220060d38c834a650d199395c0b85200313e178508b3352bfae2a86b74a00d794a35a008d5814e3c033a911054e9f954a7f362b2dd59f7146b09de2d5766b43dda99001e1d55a800306947a9a33272b8170a400627c108a11046a57e9a75f76f540db64fe6bca51ad0046ac0a71e019d48882a74fc6c565bab3ee28d613b45a2ebd677bb532003c3aa94fe0ba578f414800cd101813e2d050881352bf0d3afa34abe6dfa84b689f8d794a35a008d5814e3c033a91107567dc51ac2362b2ddb2d275ab37dda99001e1d53a7e5c18a159000790ac96fe28564001e12d85bd8a159000780b5d6ee28564001df2d65b98a159000778b556de28564001ddad45b58a159000770b4d6ce28564001db2d25af8a159000768b456ae28564001d9ad05a78a159000762b3d69628564001d7ace5a18a15900075ab34fbe28564001d59f75d3eed4c80056ab31747bb532000d8acb5cfeed4c800146b0970fbb532003142b259988965b0e26b89566806034d094ce2759dc780603a292dd9596293efd488806e5c4ea9617865d42897361b59f87568e1f5a98856b62b5b0003dda99,
0x127e08ea983a89e1101c004076024a280149204ba980c001c7884b17284d35a50362800f11a02248c03c1ea0348a121218474821051f8404920480075201250d1496d42005a8b0d741a1c2098e92108d5079704166fa0e97fa4260109805001c780430f00ac60b691721226e090aa8344e00031761e438860034340101c9e707a612251a588e46c0034268c0e81b13d3500209d89e27e08e248d989e1101c00407a164a19a827a05c003446940e8a234d6300d8a045131c0209d85f27e6a8a19a828209c9e8178a42ba2c13e8a007c0014469ad55a7b1806e5940534d2c26b00c48512c6bc191a71a268c2638002a2941a9a90ea69467cc006d2e80e5bc0432e0099b1597eed4cab2334ed168bbc5aaed9690003541c4bc89f2b6a0d8c8fa55c6565c83514800c4f96514225ede17bb64245c02b76ec24a42a298f656d2300f69a07da190348a44d218e64823951f8e48b086a2882788e470a011807a53524812ea6639da2d1146b09d59f7564668000030e25e41b9ab2306d1aa2a791a636ae25f71019d900d2b8817a60036564669de2d50001c4bc8373571652389f2ca6058d0d083e2725d01c20c01c4f165216531878aa82645d0885521a12a9007b8381a98c23621e0038f8142128d1db2d200000c3897906e6aca011800e42c8c10722e0008710821904c8b807216460839178242a98716521a12a0e23513e04e5c82821e0038f8142128d1da2d100000c3897906e6aca031846c020a195827e55c9e91b27655a2310368456e3d0926ee246d989714000c5282e95e594a2801ea66395919a7567dc51ac20001c4bc8373565004f30e2ca63c860070121408585220e54887800001c78843188388d4e3a1131e0038f00821a63c041432b05048e13f2ae4f48d93b2ad11881b422b71e8493771236cc4b8a000627c098a505d2e4144af2cac643530f1550740ec131d251400f5331cac8cd3ab3ee28d613b45a2000018712f20dcd5909468044bca382ee184baa372e68d8b8a352de8d0bd993000cb5b0c9845a00c5094614a2165a0cb9985ad8a1376582b29a24f4260178f814146b09d8acf790ac8001ab83227802a2b01a014ec8030d40000341c0114818ca0229e4e8041430805047213f16e4f4fe945003d4c06000e3c4252323f40203d23a6848a99d21a664829951fa6400092196d683f6018368b10d6252450c790a5803794a000e19c08702ea7e80306b1281b4a14852bf1f87886f294001bd3810e05c4fc8060d67cc3683b91a6c6410a10de5280037e7121c0b99f800c1aca206d12724c9147c0e61bca50006f0e3c3816f3e201c869532161248499d20e46611a8e8361ea0c9370004398a31663c014a9818352494d38cd34a3e4d19233563de5f83096e082598459620fe5783c362b2dddad4766b41d7ace75ab35d59f7000c3cd71ac1427bcc8a795f09dd7ba755ec9cd7af87220000381793229ed5719561c594d501835a7a8d48f634e320d28f53463d25702e362b2dd59f70006bad90a53d49f1582026846da5702e7567dc005b214a6b4f51d6560809a6924358060d4b0a34a650520033563e84f81334e8f8d1a3d5529e556a7a14225cd8acb146b09da2d17567dc0031935d6cedecb8328018368950d6145c08626ec22c388719720d65702e1480c83794a768b45d59f7f76a655919a0011ea429af3ba01c858e22127e087800001c788310c41675c7490800f0486b90b22545c9510f0000038f1062180218780541e725290051aec585130e0a72088547a0a21a80306d39349123d172548380b20d37682c5b009391080d041c2a504c8b80701c84c0286f294001bb8706f2dedbfb80704e10bbf1e42041cdda5100a35d8911e61c14e3f18b8f4144350060da72692246a2e6ec0380e0de528003770e0dedc03842efc7a0941d8420210520d37603401a8c00a5fd8ea2d63231a44ab890a254003807085dc0341d8420229286d,
0x12ea6300390d41c425051073410a54ac213b843c00324480c70dc71f0292f0facc458ef016bbb85a60000489f2146acab8112ea8a0b8a272de898bd9930005d8bc1729065580413f1884ec6014104e4f40bc5a0fb138f4c5003e001a5b4d6ae510a1037236020a091c27e55c9e91b88c40c9d95606c0101c9408c86b0a1a2928a0041d8096c25b1a423a6846d81ea04ea6008d601834e320d594e99a2165a2c595c0b8d798b346598d2a3b35259cd8acb790ac9d8acf7567dc0000996e2948180407236c1b81f6a60662b09f8a209e5f8302808f41ea37696040500036988d8d624614a0bd3e0264f6108388bc4f22e53b8e84e639d3a8b8076024a28012868a7a980ce3e0de3d0f062e5fa0d0496321ae0e052776b5051ac2766b413fa7ef0e440000092eec3c8589e96c5f80390933842c24c173b106cbf31223cc585147e3172088506a00c1b4c610d38e8448010f00041ce471f06e5d80897535c5c4d69733605bcc938911ee0c473810c4df846b7a194de0523761165e4c8cc11332ec374b906b2d817cb21bd2c04c4ae05c1c4388a40641bca517b326ef16abb65a4ed168bb35a0ebd673ad59aeacfbfbb532ac8cd0000126bcc580407aa701b903898566239560000e81c3436924ecab0072168308481d848a4a0e0506426cd8c8c691a6324289520e721bc0a49602608780021a71d08900e3e0dcbb0112de648ba9ae71223e608992e66c1c08629720d4b89ad70623a5d86e6ec22e5702e2f2644388711480c8bd99356466bdda997567dddb2d2768b45de2d575ab340000935e1b4c60082828849fa2027a87c9d9ac000510a1464358644bc0112e26b4b99b02de648ba9ae0e21c4bba4772a4a5bc0a4706239c31266f4329c086271223dbf08d6ec22cd70183523d8d38c834a3d4d18f435653a668859822665f10e9761ba5c83596c0be590de9602625702e148918d6a436c0501a793d8c86b22985f2740209e817684796280adaae4baa51c0aaa1952323e0700101ba3d63676d8c86b83c67e0e05261c1a08500782645c8799e21a3a88489b20e0e38f81a8340a80385807a8dca1a2928a007a99490766189fa382f664cd8acb790ac9de2d5776b51db2d2768b45d9ad075eb39d6acd7567dc00009694d34a031647a71ace2784f80993d8420e22f13c8b94ee3a13a8b84e639d3fa7ef0e440000096c2dddbfb7b70ede5ca17748e060d38d1346130d58283521d4d28cf9800da5d01c97004c4f0031427bcd7832362b2dde2d576cb49da2d1146b0bdda995646680030f6306b05224600627c0e0a107829417cbb0732b815cb719c28d613b65a4eacfbbb35a0001a534369c6b5218082766589eb0b000510a113e281c7885a4647c6589d00848e1949e817aa81f22801f000510a134d27c5038f10b6300dd1e807216148868ea21226c8383883a1ae0d02a21e0018c06562e0938f91148c03d22864aa6416aa07c06c0101c8444862192094b47e2de270234920481ea372868a4a2801ea65241d986000025a534d27e8e00413f1845046093d1da4ec604510b31386d000288509a534d07a8dc0306b0b41b483b8002addc48dbc1076cc4b8a000627c09cb90156241e86f294ac8cd3b45a2eacfb8a35840003827d35a2923db4c46c0912300faa64152188647e2de2702327c0209da3648a1912089028209c9e817aa81f22801f06c8d0a280149204ba980c14a0be5b8ce766b400071e284c5cd6b4a212c441e34d4680fc5000396006c4f81c68879a5d839a98351a78ae48c53e2985f890279d6acd146b09db2d2001c78a11ad148425888372768d81224601f54c1d2452260e00203d1b490c732411ca8fc7244f1825011a03b012924097530180038f10962e509a6b4a06c8d00413f1844f47693b1811442cc4e1b40f11a145003d4c06000e3c4258b94269ad281b1404681912200faa82b520aef8a205c9e00827653d1fa0148e09121971,
0x1768b45d9ad0146b0bdda99000024d6b1862c6a8a017e2ac5e4af1731472083f48512c000bb34a6fce04389c00225bc399731431f449c830761b00306b0b5624db1753f45c4fca7b3665e4c8943453d4c011772fc428039070710681530e0d104c8b90f0e44240e90d0950702837907d6d440b7b0f16dc4137f0536ec59b8704b70c2eb8002b6f041cb9014d351eb4b020280018a505f2dccf97b3261bca52b2334ed1688a3584ecd683bb5a8ebd673ad59a000049ad630c584f14048e1c0db30c2740213b02627a5409f8bd4e6640b70112e66d53e83d4f21dd3a8d628a004bc9914fe9fbc39102f664c007522845d8a034c48e1c13d1702e9624db0264eebc539af04fe9fbc39100001c13d2744f09f0b99b547a5048b34c0145c808cb81065d4639711e25bc39dbd02b22cf947f5671f4f5b810b41a80327d4d41b4a0d890af6387f5824d96009857e4d3d4c013102fb05503b1251505d04b1e27708c759772fc428039070710681530e0d104c8b90f0e44240e90d0950702834b020d0c15caf078ddc48db312ede41f5b5102dec3c5b7104e1c12dc30ba280018a505f2dccf9793225ecc9bb45a2ac8cd06f294eed6a0a3584ecd683af59ceb566bab3ee000049ad630c584f0704f66cd1f14113e4fc11a4738115c6dc4f08952cce14500250d14f53005c7c0d007274c383441322e428039070710681510d0944240e90f0e50702834b020d4c0ccbf060280018a505f2dccfbbb5a828d613b35a0000049ad630c584f03933800c5290314208051ac2766b400000913d2dccf82c0d801ac30330d67d13e0269326d53d8420e22f13c8b94ee3a13a8b84e639cbb18c6fe0a6dd84696c041a523d2826801c00407a0d01b9657284d1b001e6a8151a703969802ae8148998212600369740725c013076026321ac2868a4a2801ea6009969e48604688500720e0e20d02a21a1288481d21e1ca0e0500de5293fa7ef0e4415919a766b41e42b2778b55db2d2768b440000935ac618b1aa13e6300306d20e1acfa47a1e1264da8711785d8c637f0536ec234b6020d291e941340ddc48b94268d30055b3583740a44b8026278018a10786ac940a510b2b81583d069330b63423cad80a046435850d14945003d4c0130e0d104c8bb2d3c90c08d10a00e41c1c41a0544342510903a43c3941c0a01bca52b2334ecd683ab3eef21593b45a228d610000126b58c316a960e4ce1562e628e4107e90a258bc95b0e0631c0015b780855919a768b440000935ac618b1aa13edf8bb18c3385d4c6143453d4c0171f03401c9d31b3b7078cfb1e27708c75b275310a8aa90a00e41c1c41a0544342510903a43c3941c0a0000049ad630c58d509f6fc5d83818c0ca91807d5415a91489a431cc90472a3f1c914413a49024003a934d078c601c941340044b89642de2264914490c42c350060da670b99f87041e6df0b471019ee205e71c13ee509a2f2644bd9930de5295919a784b61de2d576cb480000935a6a84ff1e62cc618d3262ec1c0ba37e338044b895f2de2264202d90c2c2c4857b169c93d0bb48e672c382c55e451c0015b78085c1079b7c2d1ad04d98c3801c00406e595aa0549800d9a7039974071a600a97004c1d80907a0d1b001e998212321ac2868a4a2801ea6008bd993790ac9da2d176cb49de2d5784b615919af76a640000935a6a84ff1e62cc618d3262ec5e0ba37e2e41b4ce0112e2454b78bd4fa0cc9f0086948f49e8ef2826a49d85f8bc3722913dac6356ab92e28a004a1a292f664c00009ea4d35a7b5b62cc69930392ec5e0ba172b0c91cce0a648c2eead86c4f615da9819b100b65f86f0d801ae10250d6251c31fa90a58157914700056de0210700101b9656a81526003669c0e65d01c69802a5c0130760241e8346c007a660848c86b0a2801ea6009ddad40de5295919a790ac9da2d176cb49de2d5f76a64001ad2846a84ff1e630c7cbb070,
0x1776b51d9ad075eb39d6acd7567dc0000935ad34509a82fcd4c0cb47096d140db430560dc8e13f4700f51bcbf0612cc22cb107f2bc1e34b02028001cb733e0ec0494500250d14f530042941acb8248eed6a3af59ceb566bab3ee28d613b45a2000049ad69a2788e11721a3a88489b8241a20d02a21e001878f062e1d38fa7f2ec0453c9774ea9acb7873b1e16ec19088fa24e3d9079060ec360060d61693ba704e69bec49b82e66ccbc9912ea7e8b89f90e21c9c001570e095bf8296f61e1bc83e6ee246de083b86176dd8b3b6e20ada881b6625c5000313e04e5c80a2868a7a98022f664c3794a564669da2d1776b51d9ad075eb39d6acd7567dc51ac2000024d68a46981c8830362fcd6826c5f1400f4c44c621e4e8044570a172c2793d2a0504cc13f17ae3cf896e0225dcdb27d07a9e43ba751ac0ec04945003d4c013430572bc1e3450372c41fb7907d6d440b470972cc22b530332fc181713f2dec3c5b71045d4fd38002b6f041cb9014e1c12dc30ba5e4c8bc25b0ac8cd17b326eed6a3b45a2ebd673ad59aeacfb80035a509a60a10e05cac49b804c9ec212771d09cc73a7f4fde1c880000e09d13c27c2ee6d80390b0a44347510913641c1c41d0d643c0041a054c602bf1f1c2c5c2b27a36a9f41ea790ef6202d38002b6f041cb9014d34d4353032d1c25b45036d0c15cbf0612cc22cb107f2bc1e0a0006d2c080a53d52dccfdb34fa27c2f3770a361cf75c50ce1a8033893f01b41dc821429d4ff9af3bb21051c7b18aac8cd3b45a2eed6a3af59ceb566bab3ee28d613bc5aa1bca5787220000b98700126b5bf1b32fc0dc8e13f4700f51b83b01251400943453d4c010000126b5a5342688d19a934d3500183585c0da0ee47921904284b90112ee670ba98c2e2580b79f1714139c38256f61e1bc83e71c13dc1079b8c37ee185db6e20ada881b9443edf14714000e6384d9760e44f8316b6419a78ae2f26466180b8be2822985f0e21c9ab93b2740218b23d6fe0a4a082727a05edd91c8a007ca28012868a7a980214a0be5b8ce27e8e03794a2f664d5919a77cb59ddad475eb39d6acd784b61db2d2146b09d9ad0000024d6b4a69a0dc8e07f0d401ac98660da0ed3e0269041d13d8424f22e53b8e84ea2e1398e70de5293fa7ef0e4400037e62ed583838b2ee6700306d1621ac85c8a18f21c7986f2940003838370c5d4c60060d6510369429265923f0f10de5280007071ede8b89600225d4b01712be5ecc98002f05b8b917690a57c0414113e4ec4f4571b71246c8380084f4d4000074510a1342688d19a903c27c0d8bf00827621c9e8178b41f62801f000510a134d27c501ab8372768ba452b92e4559c38252f257ae185d6960405000396e67c4f821b7a055c08729041f8bb8bc564669ddad4146b09da2d1000024d68a46fc1c43900827617ca082727a05e290ae8a007c9fa38696041a703969802a5b8469740725c01313c00c508b328a004a1a29ea6009d9ad076cb49da2d1146b080000935a0dc525bb23804e5c80a13c67da696196c040bc1566947024107e2ee2f0b98a390a259da2d1000024d6871702df83900827e85c9ea16276854001442845022b8500062841809f3eb2f83b4bd370294a71aa238c789db1d3b908c75c20416428039070710681510903a4342510f0e5070280a3584eed6a3b85a6000049ad630c58250a648c03eadaa448a44c1b00407a611218e64823951f8e48ac27e2391c2805f81c99c6a6065a182b97e0c25783c14000c5282f96e67c4f98c07602524812ea60098f13b8463ac8500720e0e20d02a21a1288481d21e1ca0e050776b51d59f7146b09d9ad0000024d6b1862c6a88e0bb48e6d93d9b30e2701c0015b7820e5c80a69a8f5579142868a7a9802e3e0680393a2ee5f88500720e0e20d02a61c1a20991721e1c88481d21a12a0e050696041bf829b762cc5000314a0be5b99f13e6315919a,
0x19265922f8a02e00449d0082de180a082727a05e4706d8a007c3600606c0103587f0720eac9866aa4091ab99f48c6741d80928a007a980c2f2644bd9930de5280071e62ee2dc790b2e41c0ba176284d341e27d6944f8b200827a3bca09a927621e2f1068a42ba2d07d06c0101c83aaa40912319d27e08e279bc07a6edad17a6ac199a7176b2c516c906db142c24992291e182438892dc57da98a86960ce4202db1e16ec382c0d80183585ab120f53e3055627581d80928a007a980c700054bc9910de5295919a0006b38f317b7ae0dc5b8f6fc42dc31720e05d8a134c3521f62d8c406c0109f008072110a08c127a3b49d8c0076024a2801001d48a134a6ae0f2279bc0a050460c563111386d000288509a535207a6ec1124601e0f42ca4509090c23a410828fc20450186508d534b066d5099b4c07b61cf75905756202d06a00c1b41dc820e8d58ce27c36c9e45ca75170924097530181bca57872200038f317632e05c4b8b6fc42c381773720101b93e0721122c9aa89c08c9f19f07a8dc1d80928a007a980c001c798b90b6aed35aab4a2846a8139402771400f8360080e41d552048918ce83b0120f51b945003d4c06000e3cc5c85b5769ad28a113e33e391218e6482394a023e28a007a980c001c78859420784f92319d00627c1b0a104130468cb619a28d613bc5aaecd6800014869cb480313e04c5084597233e590f9146b09da2d175eb38000a434a5a00b20d37e8447dd2e1b1488c120b16d0ac4ec1f138418b3b26226278018a107f2c07c3102cc83c3180905442c24d1f0d306c3d21300ac6868317119c7c0a0a50dd2e8801a719a28d613ad59aed96900000a6b25b1ab2266f108016a30a210687082a5448400741675c878004260148698f0000178f10a010839889062ce8098c028a421565c0134200584f22b41a1c20e81d830674840074164ac838bea325f20a93600e038878004260148698fe3e051da2d1000014d590a010839881662a643c00315196c7c3b317119c7c0d1aa03001c9a9a924a68c91b0f3df2fc184b528d2c41f8a00066bc190a505f2dc8009f03869cb49a52d06c565bbb5a8ec567bad59a28d617bb532ac8cd3b35a0ed96900000a6b25d10000e4243810b1c68300b20f392c3829c7a0a282ceb86a00c41cdd86d57c8448010d31e84c0290f00124919f1f06e5d8089733605d4d716f3245c4d6979322e3d2138911ee14dcb810c4de865378148dd845b7e11ae0c470710e26b80c1ab482c98ec4c75933044ccbd3ed2e41acb21bd2c04c4ae05c2900180933e284101a92ce68cb31a52d069cb489f0381bca517b3266c565bc25b0ef16abb85a6ed168baf59ceb566bab3ee28d613b35a0ed96900000a6b25d4b72001c10601621001d059d720e6ecbb0112e66c0ba9ae2de648b89ad2f2645c488f70a6e5c08626f4329bc0a46ec22dbf08d7062383887135c060d596b6582b29a24f4260148780042293907a4d21a83c85955e3e06a97a9685678803a9734a5a0d3969346598d496701267e5702e960262590de9720d65e9f69822666688514800c5082013e070bd993362b2de42b276cb4851ac2766b41de2d5770b4dda2d175eb39d6acd7567dc000053592ea5bb263b000c4f836142082608d196c334d31c814a1b851ac2778b55d9ad076cb480041900ac98d64bb3903e4d2018966114d5a2b14000c4f913346130d496a35e0c85286e362b2dd7ace146b095919af76a65db2d200106402b263592ecd31c80306ac939a519f318704b802668c261a92d46bc190a50dc6c565bc25b0ed168ab2335eed4cbb65a4001931ac9766984f91301e91489a3f1c892409000079d49232424805047200f47e7f1238242740218b23d48a4bca089fab61b22b8db28a005248122868a49fa384865c6a983a000027a934d078d281c93c480d48e39a86a6065a581068e12da281b6860ae5f83096e082598459620fe5783c,
0x1028c60144b8026ed16880035627d8b80421432851482214c5d0d06a00cc382980201a1b44ac7a3ba434c790f00001c0748418dc7d3f9760229e4e9a773a49d4e8a733a05c4d6d9d38c5d4d71733605bcc9179322e5494b8911ee189337a194de052376116df846b8311c1c4389ae030014801ad224e04bd9ab1f46a47b1a71906947a9a31e96f46880920733442cc11332f8874bb0dd2e41acb605f2c86f4b01312b81706f2945ecc99b1596ac8cd3c8564ef16abbb5a8ed9693b45a2ecd683af59ceb566bab3ee0018c8a514803d2382248a121218474821051f8402844492481228a0041d8096a48fc1ea04694339b096cea600a5b02f97c43a66885790ac9ddad4766b40000a535a4482814118315951c4e3d20d802039281190d60006c0d2c1e353074510a11120c46b8bd4b906ae000abb45a2ac8cd000b7ac64528d10306b4081af4786ac461a71a268c261a90ea69467cb708d3001b4ba0392e009dba0526c565bb35a0ef16abb65a4ed168ab23340018bb7f69627c6782248c03c1ea9e48a121218474821051f84089c69d24812001d498bb4b28638c1124601e0f42ca4509090c23a410828fc20450186508b234c07ad2c19a7c04c9ccff1700225d479c8633e9e43ba751ad62016a7b0ac9dc53c852bf61c1616f23a1b00338e09ee28273820f21accedca1357185adbe168278019a72d2694b41af064294ca179322924097530196f0bdb160f4010068030f74842aa1002c83c8920d1c682c7121300a02435c1c0a401c0741a0929fd3f7872205ecc986f294ac8cd3c25b0ef96b3b65a428d617bb532000381762e5c7885b81140c65bf0e22c80f51b945003d4c060000e05d8b971e216c5dc5b8f2e89f5a534d2845901124601e0f42ca4509090c23a410828fc20450186508d5356016d502a1ac0306ac3b4bf0ded301eb4b06770812a7c04ce18fd2734e25d008d8a1605c48fa49025d4c0631e15749852cc006d308189a90eb2e0099a30992e80e3820f36f85a27714e9ec2b3160f4010068030f74842aa1002c83c8920d1c682c7121300a02435c1c0a401c0741a0929d46b2790ef62016c852be1b00306b33a5e4c89b1596eed6a2b23349fd3f17b3261bca53b65a4ed168bbe5acef16a8000e05d8b971e216e058c9ae3486984f96eb0d218cf8060d642c3691d90e2243794a0001c0bb172e3c42d8cb7e7176f5c196f23a234d717a96c0bdd9ad0000c65bf5bd14a650ca5b23d52e41abb45a20018cdbd14a6b8bd0112ea7e8b89f970e095bd878b86176db8822f2644bd993564669ddad475eb38000702ec5c9c096e142554ca5b23d52e41a8a400627cbd0a11036d01f1af3bade049c841e51f039c7b23ac583d41a092c98f142a2aac785580401a00c3dd210aa01c0752614a8400b20f22402435c1c0a483471a0b1c484c02bb45a228d613ad59aac8cd0000e05d98c972e3c42dbf38bb7ae0c3696f23a0881eaae48c03e2f21e48a121218474821051f84028467dad17a6960cd3e0264ea73ecb14571c13ee509a49204ba980c4ee29d3d856b0e0b2499224e66413c9cdb142c2438894fe9f95919a784b63c39100001c0bb172e3c42d8bb2763edf9c5dbd7061b4b789f2f45901ea3769867ca2801ea6030baa238f81ccd79dd9083ca3d91d71c13ee509a564669e12d80001c0bb172e3c42d8bb1f6fce2edeb832de27d3eb4a28467c37cbe0ed708129aa030e18d49ad014694679a90eb2e0099a30992e80e1a71a33001b38e09f7284d3bb5a8ac8cd1b1596f096c3bc5aaed9693b45a2000381762e5c7885b1763edf9c5dbd7066b84f94269867c4496e2bf21885c84128e000adbc042e083cdbe168ac8cd3b65a4ed16880013e5c8bc1760d667407a470489143255320b5503e0360080e42224310c904a5a3f16f1381193e2c80ec04a49025d4c06000e3cc5dc5b8f2165c8381742ec509a683c4fad28b217ab2c515ad906,
0x1335e1c883bb5a828d613b35a0ebd673ad59aeacfb80035ad344f27b6321c035a7c2ea2b80390934441c4ec2a1b14bcbfb262f683c3190b09284452d1f0d306c3d527156010068032f4c8854d920fee28275c61bec5c124c301691807d5320ad5cde24310d1381193e0108fcb913b0be914322411205041393d02f558c3c5215d5503e45003e9240900701c43c0021300a434c7f1f1c20248e03d46ed2c084b7040280018a522451400f53004ac8cd3be5acecd680a3584000d6b4d13c9ed8c86b284c79a783715c059069bf4169300021242083a9797f21f72c27cc709ae3d5eb5b55b65d3bd631aaf096c2b2334000d68a14f61ac1ba4764c5ec0390b1d841c5f90903b0988141c0d40018c90e218c8c0197a10c9080793e0108fcb913b0bf558c3c5215cd381ca470cb2e8a3b193976fc3ca7a2c8e0cc61740225c48327d39892409179322e1c12dc30ba0f51bb4b0212dc10145003d4c0113d02e50413c5003e904482450c95503e3b65a4ac8cd17b326ecd683bb5a8000d69420e05d9a697214364cb7037b105c00b20d0e084452a0f2e082cdf10846b49c55d21301074bfa1300a0000471e630c780296c20cd6826c5f1413188793a01172c2793f22ae3cb0145003d4c01179322dec3c5b7104f096c2b2334ebd6700035a508380a106e4f0a027c2e2418132795e89d50027339c9dcbc27f4fde1c880000e164d3e27a2ea5900306b0b81b41dc8f2432085086f2940003837e7165ccac0930d801a3e0730d6168b7155b126e1bc83eb6a205c0015b7820e5c80a0de5295919a768b45d6acd0001c0bb0a135a509a61722580881e98448c03e2395848a121218474821051f8404920480075261cd08a192a02c83c9520b374835252114960010952aa2e46c020370fa0f42cc5b357140619422c80e48da7b0ad61c1606c00c1acceb4b0205dca04b71c6c8cf031426ec409b42717f0608cc1417c0ec04f530194ac96979322abcea5bb3aac5834b8a09d7185a9733f0e2033dc40bcd30053560166b00c1a90eb2e0099a30992e80e1a52d06bc191a72d229452318301480b820e02c834b721125882d22a1300b3081886f294ef96b1b1596ac8cd7bb532ed9693b45a2ef16a800e3c0168f8706fc6a84f9071c662aaf8fc06c011230bb07a8dc1d80928a007a980c001c79571aa69ad5d911766949e81c1422c82ed2382428669ea983a89e1100071e62eab8d51766949e81c91b0ee9e01358805a9d4ba27321d214afd852865bcf8b7d1fede41f5b921b6d4594b41992c00db483d0d10825503835306a2461769f419a7b0ac9dc53d870581b00306b33a5dca00380080f41a037236d800f38e09ee2827356016e000ab4c015190d64cc1097284d5c616b30818dbc0432e0099431c6278019ab194d28670a10400ec04945003d4c062af2285e4c89733f09fd3f2b2334ec567bad59a1bca53c8564f096c3be5aced1688a3584ecd687bb5320038f31162a290d6b176441c1bf38996e38c0306b0b81b41dc8f1152083a06f2940018bb220e0df9c59772800590792d4224b10696ea547828f1394162da138bf8360e08311d00832804957216345c504e64410d900d27000558c028b8c2d6610319800dade02197004c4f00314a655579d44260158b1b7e3e05050820b767555919a77cb59de2d5768b4451ac2766b40004b70e0df9c49ab194059089bd41e910002124148328d92602c83c69a112594a148d1e2728343842534306c4d90800e82ceb90f00084c0290d31e0038f3176424280400520c474089755e45c4ff17b327e1c880002f05c8bb16e4e643957c643580d80203d29a50c718395605e0ab34a380d851697718c5cc51c991012144b4820fc0ec049450035a0fda49024001c0b956fcc5d8cb2dea41c46f0e22ee6e4b99f80002838f317632e05c4b8b6fc42c380d100e41c1c10903b0689c41c0d40080690d31e024ab80701c43c0071f,
0x14f691cd48112e2664baa052f664c007520725e0b91764f691d3e16e2826a437cbe03370812b520d8e182dd5a14d6387f3bb5a8ac8cd00035a0e44f86d4f691d8f8fe186508d64510b31941a000632511a6b6107a3a81a03c009190d60390d850cc00372f6d4c0cb6003cd5805b4c0146b00c1ab0ed2fc37dc204ae182dd5a14d6387f31e1c26bc191a52d069cb48a514930818ccc1086a43acb802668c264ba0380ec04945003d4c0671f03401c2c1b1596eed6a2b2334ed9693b45a2f21593be5adeed4c80063227c36b162149ed23b231c20d2321ac078010a198006e5ec1c9046c0079ab00b698029a281b358722588b264e362da03ea5e5fe1589d830465bc0af42229483167a98352c0130a4e2ad881a797004e5d01c9840c6660844260141d80928a007a980c41e18e8f8690080340197a21a63c0482a8360e087800e3e0680385875ab355919a790ac9df2d676cb49da2d1000c644f86d62c4293da47646c78708b296006eda03e688411bc0afa98352c013062069c0482a8360e18f8a6ab61b1a981997e1bc858e2b840958c05770c7eac402d2e80464295f2e2454b78bd4fa0cd8b856b0e0b0360066fe0a5c00150d6676dd846b780844f003142081910fc96c042af13f6946f01c00407a1662d8c48a030a270232f22e887800076027a980ce3e38452912698654bb84275ab355919a776b50bd9930de529d9ad0768b4451ac2f0e4400027b0e05c8d694206cd5d2393f13601c868ea21226c838380004388541b0701c10601621001d088a54164ac838be41e18e938aba325f20a936a3e1a40200d0065e88698f00e038878004260140071e646c598c90a63cc40041a700627c098a12592e4050a522428d613b45a2000381762e46b4a134c32a2b8b99580e2652c41cb6301958b82448c03ea99052de2f52188647e2de27023492049bf829b762cdc504eb8c37c1e9bb28a004bc8ba48224122864aa81f01b17e6a60665f8306960425b82068e12e5984568a06e5883f6860ae5783c14000c4f83114a44ba98027567dc51ac277cb59d6acd75eb39d9ad0776b53c3910564668001ad9845093da764f8d349f9052ac5dc5117360f2083f0006fc5e13b3160e265011c4f0884f8bf0380080ec0483d37651400800ea4d09a2346694d48a10362fc08c9f17e89e6f01ea372866001b97b076024a2801001d49a6b42688d19a5352646d5cc202207aab12300f8b48752284848611d2084147e10124812001d4991b572866001124601e5080424338a8fd3013f1884ec43a450c89044803d0b25041393d02f578c545a0fb5503e45003e51400a49024003a934d6ae0dcbd8272804ee2801f06c5f89f82389e6f1ab00b07a8de610df2864aae384e61e2a9c587f82645ec98a92120759197a8381a81d80928a007a98026860ae5783c68a06e5883f68e12e598456960425b8206a60665f83021e0038f8e177cb595919a776b51d9ad075eb39d6acd7567dc001ad69a2853db192181ac0193b1bf71c274c3016e2c3fb572f364c54b232f4008068052a6c7c7f315394c5c2b58f4e961536d872ea9f05706a00c1b55b3812aad24664b528cd2c084b7040d4c0ccbf060280018a5224c602b80701c43c0010d31fc7c708092385dc213be5acac8cd06f295e1c883bb5a828d613b35a0ec56780035ad36c489e4f61c0b916e15c05c9e1068a007c1b17e07a8dca1b1027e454a09992e0044ba8ae076024a2801ea6009a182b95e0f1a281b9620fda384b966115a581096e081a981997e0c05000314a448bc8ba2ee108bd993f0e441ddad4146b09d9ad075eb39d6acd7567dc001ad69a2793db190e05c8b706b4f82b811c4f0884f8bf0380080dc5734e0732e8a3b1f1fc0f51bdbf0f363cf9143622e0cc648a18e0ec04945003d4c013430572bc1e3450372c41fb470972cc22b4b0212dc103530332fc1838704b70c2e8a000629489179174ed9692b2,
0x140a9f4543521b71584f9400a163d39b1f1fc5e4c88380080ec0489e006284ca943045d4c010a52245dc2117b327e1c880a3584000d683c48e1c01b27b6941b4280e12161258c16c8361e80200d006389910a96409dac906db204324792191a6c4b905021a63c04a3d00e03887800e3e445a600a97004dc4067b88179c504eb8c2d58b824aa60e98f8fe13c00c50995286088529120700101d809ea600851ac2564669df2d6778b55da2d10006b41e2470e00d93db4a0da50028007212684858ec20e2fe1228f84c4080010e218c85918031c415d8ca5ab100b6aa89090a57d200502de3953e8e22f2645a600a97004dc0015b78085ab00b9840c44f003142654a182214a448bb84227e08e2784462e092a983a0700101d809ea600bc391077cb5851ac2564669da2d10006b41e2470e00d93db4a0da500b90501c242c71322152c602bd922f3620e671f222e000adbc042dfd5ac832ac5dc2117932361c99787220ac8cd3b45a20012387014027da6b574f6c58369724fa388cf90a35361c9931704921c79d530745d008b4b1cc5c58745102f13c7693c0a0c602bd8805b214af96f1ca6bc191a52d069cb4f1f2220e00203b013d4c0138002b6f01093f136d5805cc20621b00306b33a5e4c889e006284ca8a52245ecc986f29428d613be5acac8cd3b45a3eed4c80035a5081e2474801c0bb0364f6500b927c0a067ec393221469d8b82401271ea983a69639a438f32e8044b89af6224c240909b022bdbe8ff6f20fadc90db6a2c9910fc9683325801babc4fda41856883662d88789e302261598902789d00835e0c8d296834e5a78f91169802a5c01327e26dab00b9840c5a9aa5ab69718f8fe0700101d8098ae140a2801ea60098c057b100b64295f0d80183599d2f2645c0015b780844f003142654529122f664d5919a762b3dd6acd768b4451ac20de529df2d6f76a64001ad2840f123a400e05d81b27b2805c8b713c0a00b2c30566fe0a58b257b7611aa929d96c0415919a766b40001ad48e0e44fa7b0db139a58e60104ed8693d2a051400800ea4509239780729eca013e4f85bc7280f48a121218474821051f8402842dd24812ea6008001ad06c0f03817648c2dc5e96e22a9f45458f0b61b00338704a1accedc30de5ccfc4be032dfc14b520d96ec2355a25f2d80824401ed28de24310c904a5a3f16f1381193e0104f40b93b373140d5356016d30054c20632e009b5a09ae2033b540a8d381ccc61c17102f4c006d2e80e09e006284ca8a522451400a490240e00203b0125e4c89411c9d4c0106f294ac8cd3bb5a8ecd683be5aced168bc25b0ef16abb65a428d6100035a0d81e0702ec918a10b71c890c732411ca003a903c48c5047217e6a6065a581068e12da281b6860ae5f83096e082598459620fe5783cea6009ddad4766b41d7ace75ab35d59f70006b41b1421426540ccbf0ded48365c204b56897b863f49100797402290c4317122a904a5a3f16e4f80413b3724f40bc50354d6826b540a8d381cb8002b318704c006d2e80e5bc04251400a49025d4c01179322d30cabbb5a8ac8cd17b326f096c3bc5aaed9693b45a2000d683c0721c0bb2462845c9aba7c2dc5004f91501e90531a4338a914e15621b95789fd5627a8fcfe45f14116c43c530be92409000ea40f01ca466aed3dad93b37270d2100fab86251f9fd8b23b9228644822409e008aa82b49f8c2276568a280149204800752072918a134d280d56281aa2fe8442aa0f1a74b8c1d200f74a08080201a014a9b15395614a1b7d1ff6e486b261aac80e24b41995886e55c312d20c2c5f1df1647744c4264f004141352c7c7f16f0c09f4bcc8e0db64c54b231c251400f530044ecad13f184d502a4c006cd5805cc2062e28275c616ad6826cc61c084c0280905506c1c10f001c7c0d0070b0ac8cd3b159ef096c3be5acef16a8006326b4a10398a05e0b917613e1b58b10a,
0x176cb48000a19756f87f0b476cb48005be13e2d00e3b65a40025d09f0380d5da2d10012e452835106ed1688001432e2de083042ed168800b7827c10813768b44004b813e04c17bb35a00025b0a505e2cdd9ad0000286dd8b3040ecd680001432dc102c4762b3c000a1b723b4a33b159e00050cb51d6435d8acf00027e5adb91cc209d7ace000286db88208aebd670001432cc2289875ab34004b014a26040bad59a00050db51020fdd6acd0002865883f164eb56680013f2c6da8b205ceacfb80095c294170977567dc000a1b6625c1e3ab3ee00050caf0784d15919a000e52e88e509eac8cd00071d72c27a875646680038cb92384272b2334001c55c709c19d5919a000e22e286704aac8cd000b84e1c1287956466800382b7e1e40aab2334001c05bd02a0a55919a0016e9bf8291feac8cd000b70df46f078564668005b66f61e01f2b2334002da37907c2455919a0016c9bb89104c9fd3f0004e89e1392764f49f013018362b2c001ac34c6b8d21a23506a80c0112f664c001702e45d8ba1782dc044018a3584000520a013c00c0306f2940003806a0d80186f070194dfc14b94268e2033b8002b6ec235d02917102f5bc04227801b1636e284104b62266a80c1a92d468c264ba2006bc191a52d069cb48a5148ac8cd3b35a0f21593bc5aaed1688a35846c565fbb532003a931900acb4d60460a44280390d41a424aa1072a509d4a41d0d6000873236320246d97a0040348698f00e03887800001c7991b190080206c80407a3a81b97b6c0079ab00b69802a660849840c65c013076024a2801790ac9df2d6768b44007526326b41c09f182034019020121ac0287a84e3b20e05283412400006646c658b10b17a0e0858eb8344e21128d004034028ac62c69804a0363c86196a2289c368a12378ac622328340780101c89f69636da98c168a2f41d80928a005b001e9982101b97b6ac02e6103169802a5c013768b45df2d6790ac80000621dd493ed3535a27c3689f13e9149783d5368fd29d5b0d91246cd4d208003a927d35a0d836b446a4d281c89f052df8165bb08d61819cb6020ac8cd3b35a00013e9ad13e1b5a58db01e91c1124108290cb894213f54c1d249024003a927d35a0d83683947c0f12234a13e1e1bd108b6eb0ec113196412da31e78946949e00828227e2b8db6a63049d89e892365a28bd27e08c4f00389e11050995070010a2801ea65241d98614a4495919a75eb3851ac20001b5a527d078508d683613e095c305bb861bec70a897c0655919a776b500006d4fa6b44fb531820f9bc0afb6a2cac00fd96006d5919a75ab340006d4fa6b44fb4517a6d93c8b94ea2e0bb09b4fa0cec382c6fe0a6dd84696c043c3910564669d9ad00006b53d07013e1b4b9142072d2c4d9982800209e95027e2f4b70c027626ca2801ea6008bc991700056de0214ee29d3e833b0e0b1bf829b7611a5b010564669d9ad0768b44001ad4f41c04f86d2e45081cb4b2ec26c132790ee9d46b58805b214afa7321c9fd3f0004f45e1c086d2e49d93e1762dc3003ba7804d62016a752e9214afa7321d614a196f3e2df47fb7907d6e486db51652d0664b0036d20c2b441b3130acc4813c5e4c8b8002b6f010b8e09f7284d27714e9f419d87058dfc14dbb08d2d80827f4fcac8cd3b159eeb566bb35a0f096c3b45a2000d6a7a0e027c36972072d2cbb13b136020a08c127a3b49d8c089c3983600627e26c3599d2e67e1bf829b7611a5b010694140bb84228a004bc9910700101d80971019ee205e6ac02e6103113c00c5099528608ba980214a4483794a564669d9ad0f0e441df2d6146b09de2d50006b41e2470e00d93d8503f05c8ceb7f3da1a80306d0a161c9931704954c1d1793220e00203b012e2033dc40bc278018a132a50c11753004294891770841bca5787220ac8cd3bc5aa28d6100035a0f12387006c9eda50500225cc8b16f3305c4cc975,
0x1426014a28014920488698f0700101b91800403403935076027a980ce3e0501e94d2f0558b98c52ee14e3d0926ee246d98979041f9bf829b762cc000711426ad87004010c64560809308b5ca0e56c007ae810f9982100032d0e26b44f89e1236cc4bb7612428001c7b18a27c109722ad6f40a9792bce04e04820fc00038976148df9a50951a9534f324632c4284ac4813c4e80413f20a9f4ba9094696182b31223cc40ae4c30165041393d02ec58ca03d46f1f95a47c3d8d5cbdc5003edfc14b4b020dec3c37907cd140d83632b6ec59cb70416dc415b51032c41f8a000627c87dd11cae54404980c2cb03bc300754d12790d31e5e45d21300a43c0000701c0245e27a6109dc7471f06e29489145003d4c0100069a6b4a10712ee1589351a512834b720b16d05d0451e2724180380401a00c9c41b07001c0710f00084c0290d31e0038f00862ec4c8410a12a034019e300a2b00000800d4d618b2c0ee01c8591a212690839a3000438864300747b435006b0e5d43689fa6893d3e1b64260148780000e0393c8b94ea2e38f8372ec0901b97b6ac02da58cf9840c44f0031422cedd0296fc0eba980214a4480031769a6b4a107004808d8c08864450242094714139a7039700056e30b5974072de02113c00c508770d40183683b9041d38f8372ec0e852912000c5da69ad2841c1bf03a09d7186fb8b33930c05b572f60d8caf530045d81d00062ed34d69420e0df85087704c9ec572790ee9d46b5882e09f4332772f09cce716f0c16483fc8e0b81a80306d12ae28275c61bf30c05b572f6e1c12b7b0f0e046083632b70c2edb71042800189f075d4c010a52245e4c89730880018bb4d35a5083837e2ec0e80897518e5c47896f1e522c58c7f2852144a8002f05c8bb3806f4e18368951369ec2b0380080f41a34a04961c160372f61b00336003cd580586b33b330424c20620ec04c6435851400f530045e4c89730880018bb4d35a5083837e2ec27c1d03aaa40901c00448c2dc1ea37076024a2801ea60080031769a6b4a10702ec0d9a50240b8e282706a00d7186f86d12730c05c8f0c11f039b572f6de41f16e2aa0d8cadb5103d4c0100069a6b4a10702e45d9c08a118202dab97b98437c1b19514000c4f85eb8e13ae2867716561c49f8ea600852912000d34d69420e0df8b984402e4f00413b373140d51411c891c1213f04754c1d44f088d2c084b71940f475143300d800f35a09ad5805b540a8d3005038183330424c61c130818cc006d2e0099450026b02332c1594d127a1300a0106c8091b643c007530180038f323632d3d8b89f04626c360064f61403599d48c2dcbb914642474838e3a3c4e60d838216344b99f8356329bf8cf69433887800070305c0015b78085c4067b88179c504eb8c2d41e8ea28a0045099506e5edab00b9840c5a600a97004cbc9910e22024c22d6c007a6608435811ba980c6582b29a24f426015ca0e5ba043c0071e63202002b1713e50a5b8ca00c1acf986d077234904820e80018bb890e0df9901772280c95919af76a64000a435e0c88a7bb532001579ad2202ebc39100009ecbc8ba085e1c880002ee1c13d842173e1c880004f25dc5c8e8f0e440002772ee3a05c7872200013a97717039fc39100009ccbb8e75e7e1c880004ee5d499200f0e440002752ea4c0fff872200013a97325e643c39100001c13996f22a215e42b200133452885594f2159000143332e8111290f2159000ba027c87884790ac8004cc13e21087bc25b000050cc6b944384d3c25b0002e509f134381e12d80013184f8e0590f016b800b9027c868df77cb58000a19857186f8b577cb58005c613e2d418bbe5ac0026109f062265de2d50013045289958cef16a800143712600ff0bcef16a800b8827c2f036778b54004c013e0d82ebbb5a800050dc30ba0c1ddad40002865f8300deeed6a00013f2fee186f0dced96900097629437147,
0x1086e000adbc1072e4140a000627c231ad0ec2944c4b1192000d5b10644c61a21771425f8a192a06e595a98a868e4c5a28fd6865cda583369c5d9aa1336980f6c785bb06422c08afafe506c382cb142c2c810cb100b4360064f86da4396291a482428880d62b13c8b94ea2e1c10792ec556df0fe2de7c65d8d071c13d8d9dab9443a918fb98e49d0801664e784b99f841a1c2159a271019dc001521001ee20ffb7820d0792d416924858ec20e2fe608d29720a2951de84c409908e263236487800426014a2801ea60303887e61e7bcd78326ee246d98976f20fada8816f61e2db8826fe0a6dd8b370e096e185d21a63c0100d00a44e5b82014000c4f84614a262588c935a1d80380ee3e050001ab6200219188c1b20246d80508ccb094322086c60144cc10930818cb802643c00753019c7c0a0003566b04f8460c6838b351f0d20106c90b17ac5c118091b6c8821b4e072c60144c20632e80e4b8026278018a10ecd140d80701c43c0071f0281c43f0a51312c464800356c40d687613e1b00327c36c2785d06b1589e45ca751705d8509730ec0d8bf143254d4c0cb4b020d1c25b0f1eed0c15cbf0612dc104b308b2bc1e00701c43c007530194d127a1300bc7c0a0003561c0d6b441421d871322086c80694c21bf3007fdc709c0080690d31f71433b8b2b0024d9b893f001c0737f0536ec598052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d587035a284b98760225d4b217120c9f43316f0c16483fc8e0b8e28275c61be9ec9dcc30165041393d02ec601400201a434c7b572f71400fcb8248024d434c25801c07143254d0c15b0f1ef2bc1e753018014a9b151972d475b1f0ed2fc183171192dc1010f001c7c0a06a00c1b439979322000d587035a2841b9762e42840897518e5c47896f0e65cc50c8b1631fca147d12720c1db7907d6d440b7b0f16dc4137f0536ec59b8704b70c2e8002f0284bb06d0e6471a600a0102ea5c0fa6302f0360060d62b13e1b64f22e53a8b80006ac381ad1420dc4f1771740b6c49b8700055a6924b7820e428889720a0a192a6860ad878f795e0f3a980ce3e050b98a19062898b88c96e080360060d62b0001ab0e06b4509776302f036b8a09d64c335c61bed5cbdc8f11530c21b4c014c8c6ccb81f5d4c060052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d59ad1420dcbba7d0da0218c8ba1b20246db18174c88560052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d58a12ee1ac56015702252de08390a2225c8280006ac509770d6c605d04e716172e30df91e22a618430006ac509770d6c88560532ec2563d0926fe0a5a58106ee245878f7b762ce5b820b6625e5783c14000c4f8ac3581f8001ab1481c43f12865a27a660840006ac389ad13e2b06c8091b60142332c250c8821b18051330424c20632e00989e0062843f10f001d4c0671f028000d58a40e26b03f11721a66c849518241a20a17d0101f8878006223e002913e3e051879ef354060d7832352494d38cd34a3e4d192314a0ba5f83096e082598459620fe5783c0001c4d60a10fc03d23a5648a95520a54a98a6a248ba4869651fa588a2a7eaaaa069a58642896700056de0839720a18c8ac0700101b918004035888f89620fc0393507a535a22252f0558b98c52ee14e3d0926ee246d98979041f9bf829b762ce3e1ec6f20fada881076024a280149204ba980ce3e050000711426ad870040101f8041434245050893d4204ecad13f184001881448a11245d02248c03ca100847e9749da19abaaa62caa86aa6d121a5b27e8524698daaea8a29aa171019da7a2cb883fe439f0982349c1079642406df0fe2828709ea1b48a98920a61a5234e5d8d08b6aaaafaab41c0598d9816ae8c1058b683e27247abb20c01dc504e216532e30df4221550696f21207661843a401ee0e06a64636487800,
0x171c13ee509a2826813d8508a02b6aa86548c2dc1c00407a0d2321ac28a005b001e9982101d80906e5edab00b9840c53e89f0d8018358232f26469a24f426017a980221e0038f81a00e1618b8240e20b1a600a97004c0009f35a5098c17690c0cc089753645c48f9731465bc791770ad234c6c873e12144b1792b6e000adbc042e083cdbe168e2033dc40bcd30054b80266ac0600013e6b4a107105815508016a407650687083a074840074164ac838bea325f20a93662205107863a3e1a4020d921a63d0980521e000858bde3e0680385862e091a600a97004ca19806ac02e61031ea60080000813e6b591b190e0050bfa111f74b86c522304c991931a2c5248a24862161a80306d13e9f0db2791729d45c17616e91c6a54d208d140dcb1028c509bc2b13b07c4e418232418b3b820f36f85a38e09f7284d0380080f41a46435851400b6003d3304203b0120dcbdb5601730818f5300443c0053449e84c02f1f03401c2c20f0c747c34b17048d30054b80260000409f35a5083810a00ac440a1324ec300ba0112e60a13a9742e26bd3e89fb0a50e409090d8018358236fa37adc8e6968331a41e8aa07053d85048c2dcbb8142de7c5bc83e6888e6da8b2700056de02171c13ee509a0700101e8348c86b0a28016c007a660840760241b97b6ac02e61031ea6008bc99121e0029a24f4260178f81a00e1618b82469802a5c01300027cd69420e001588c2a62b2c40a00827a3bc9d8a08bc372b18d564e3629797f422296938ab63e29aad86c6a60665f86fb84095c305b27e65ec71772824593c1b56b4136630e00700101d8092f264507863a3e1a53d85006e5edab00b9840c41e8348c86b0a28016c007a660844fa27e9a24f426017a980221e0038f81a00e1618b82469802a5c01300027cd69420e0016152470da9d0b98284632415e17233ae3070dc821a0004f9782ec1ac119eb0d401ac00fd0da24d3e1b68f88913c8b94ea2e000070622d15bc1770285fd088fba5c362911828562760f89c20c59d07863a3e1a4858bd0083658b82364c49d91043634341a70396300a0d604698c382610319740725c01313c00c528859985ad960778600e88698f0120305083f9603e18802ca6893d0980521e0000380ee3e050001ab0182f58b82464410d8c0286980288515735811a6103197004c4f0030e21f85294e2868a40380eea60338f8141420fe580f86200b0001ab0120308b90d336424a8c120d1050be808058c3cf78a000627c231ad0ec6bc190a51312c46490f001c7c0a000356c401600f48670d20a5e48e4b9229c247e5caae2a6aac61c1b17e2864a9a98a868e4c5a28fd6865cda58336a84cda7176b1e16ec1908b022bebf941b0e0b2c810cb142c0360064f86da4692090e588358ac4f22e53a8b871019cbb011b883fcb89602de7c4ba98c982349c704f7041e590901b9443adf0fea5234e639279763410701664e7858d9814162da1589d83e270830072165310885541a5bc8481da401ee0e06a630284b995871413ae30df98610d9188c0040348698f00e0388780042601524812ea60338f8142f26443887e61e7bcd78326ee246d98976f20fada8816f61e2db88200a44e5b8206fe0a6dd8b370e096e185d14000c4f84635a1d852898962324001ab620020160afb003f4360064f86d9a20a10d62b13c8b94ea2e0bb0ba700056de0839720a03887e6f20fada88171413ae30df98610c5000313e118d687614a262588c90006ad883226302842e48f0c01a80316e0221b4399793225ccac37f0536ec599713f2dec3c5b71045d4fd38704b70c2e8000e0285c5b812ec2e8bf1432540dcbdb53150d1c98b432e6d2c19b560ccd301ed8f0b760c8457f28361c165920db6201686c00c9f0db48f1152144406b1589e45ca75171d4c0671f0281c43f30f3de6bc193771236cc4bb7b0f16dc4137f0536ec59b8704b70c2eb8a09d7186fcc3,
0x10005dd8c86b69a0100d87269a6a052826358030500030000240c812ea600800249024007a98020005140081997e084d600c000d4c0c01096e070d600c000d2c0804b966050d600c000d1c0a01b96204cd600c000d140982b95e010d600c000d0c0200235803000753004060d580c3520a4d782534a0a8d382c3460a0001ac0180c8528260006bc12825b86090003870484965f8210006a414829b760800037f0403365b81c00069c160deb720680037d0343e6598140006941512396204c001a3050246d9809000ddc0482e95e010000a504c1745000300170c1203014000c004bf0422cc500030016ec1002014000c004b70383b4500030016e40d04514000c004b30280fc500030012c40989714000c005b30120f0500030012bc0205283a1ac8503821e6798c04a8340a98b8240e20b0a1a296981cba9802358060d184c3521d65d01c97004c4f00334e5a4d296814a024d798b010010d580c0002800190396c0bc0000914a0250d316144c3829c822151e82886a00c1b46ec980c2cb03b9760230c01d53449e5d4d71733605bcc917135a5e4c890d31e84c0290f000e5494b8911ee0431376116df846b8311c1c438f1f034008069ae03001c9d0052006a47b1a71906947a9a31e8c64521ad22533442cc11332ec374b906b2d817cae05c290021ab01800050008008141230b707a3a98c057b100b64295f2e6484b786091c1b6c98a94f4010360060d608cbb8332f26443889e6581de1803aa6893c8698f42601487800e3e0680393c6460501b97b28a005ab00b698029b001eea6008d6018714138d184c700054d4875998212e30b59840c65d01cb780865c01313c00cd396934a5a0d7832356030000a0010290021222dc0fa491452ea4c0b992fb2e73d3a00471c13ee509a4fa27c360060d608cbb8332f26443889e6581de1803a21a63e9a24f426017a980221e0038f81a00e4f1918140000204f9ad4f40100390713a424aa10b0930a8144273bf06c3d00401a00c1cb261aac80e23180cb5886e55c31355056c5f1df1647745102e4f00413b10f1689f8380084fccbd5f1f80f41a246176c5c124643585048b14340c5c86016f1132185827714f62ce6d874dc9e01338002b6f010b820f36f85a2af220d800f4cc108d502a4c006cd6826cc61c00ec049450020dcbdb4c0152e009b5601730818a7d13e1b00306b0465dc199793221c44f32c0ef0c01d10d31f4d127a1300bd4c0110f001c7c0d007278c8c0a1ab0180000409f35a9e93a0042fe83c69a110ab4b8c1d282034803d800424c6590b270060e43016e07d2383697526564cbc27604c5ccdab8002b6f010b8a09d7185a86c00c1ac119793220004f8702ec9f13d2744f00988a96e1809c8131793225ccda8007021c0bb06d4f89e93a2784ec0980306d13e1ac2e27c04d23c4527b0849e45ca771d09d45c2731cee28275c616bd4c0110f0014d127a1300bc7c0d0072780004f9ad6441c0bb83300c1b44f86b1289f0134851109ec212791729dc742751709cc739760674d127a1300a43c0071f03401c2c319028c5c1207105850cc038002b6f010f53004d30054b8026d5805cc20620000409f35ac8c0a17f41e4b5088fba5c60e951dea447680100d00a5b18f8a6ab61b1930d56344b9a9819ac4372ab13d97e1be2f8a08a617ee1025274021c305b27e65ec71774f06d53a92f2e40f8ba8f32de2264303327a05d3e89f8a02b436006aaa1953d8500d608d230b769c0e65d01c6b4136630e02f2644a09a06320501c00407a0d2321ac28a005b001e9982101d80906e5ec87800a6893d09805e3e0680385862e0903882c286601ab00b9840c7a980269802a5c0130000204f9ad6465d81990cb229d646a2f4ec300b8011700056de02171019ee205e00027cbc1764f41b53e16e2e85c81f1324ec300ba0112de7c5bc83eb6a2ca5801b688639a589b2e68a8b891f700056de021,
0x114000e6180b001718058278a00340014101a05e2800d0004f40701c0d4019ab8020009f40100b358031ab80200130c0581f6980041b0090011400697bea6009a600106c02400357004111bf820358031a60010e2010a18080005cc0519535803050003286020000360121641e0228a030d2300f6300512284848611d2084147e1038faeb698007a980249204800143010554b9a062dec3ca119506e0053e83db10169c0015b7820e5c80a0e2010500032ee003a98022f2014d600c0d40180034c0026ad919802840062d07d6ac02e610dfb8e139c58ba700056de08397202ba9802358030500032ee00038804000d301b80127cd502a4591dd3007f93c0117143394122ce24fc1722589f41ed880b44ec4393f1891683eb560173086fdc709ce2c5d38002b6f041cb90146b0060a000651400f530045e402b7f0401c4021770001a8030006980dca10010465e4029770001a80300013e01c030710081b4038000d4018399770002800197900a000368073221c4020002f20144ab4b020dfc100a504c5dc000000e201033b892197107fd912673042a35527d1647713c010504722471f84fc6213b10f578c545a0fad580f48d240c8480d291a68380b20b16c4180390b2988442aa0d2de4240ed200f7070353231b2c600d80201a0f4dd83632a014a99432549f0db31f2c6c5c3a3152bac3c7807110122c58c8307720484c7b20ee506e86c02726030b2c0ef0c01d53449e434c7a1300a43c0000701c9e45ca75171c7c1b8a00066b006145003d4c01009032d4c0c34b020d0c02387048dfc1037d034ddc048002ee0002738b0db7186fd930cd30c05a7c36c1c4403941bb26030b2c0ef0c01d10d31f4d127a1300a01c072751709e45cc8f114c8c6cb18036014a9b1f2c722c58b152bb20484b170e920c1d86c02643c0071f06e280019ac018dfc1037d034e1c12009032000bbb5603c2192100f27c0211fa0127653c840072163b0838bf84c4099108a91c1b5c504eb8c37ca082727a05d2386548a19120890b2619a6180b8a007eaa07c6ae5eda601b90a2213e1b60e2201ca0dd930185960778600e88698fa6893d098054ea2e13c8b906c6541e9bb2864a9878f08f641c0100d00a54d8f9639162c58a95d9024258b8749060ec3601321e0000380ee3e0dfa9802492048a280114000cd600c012065bf8206fa069c3824696041a9818686011bb8090005dd8c01b02ae0416dbc1076241ecb90149f0db071100e506e86c02726030b2c0ef0c01d10d31e43c0053449e84c0280701dc7c1ba751709e45c8a00066b006009032000bbc8469806c054b8106d34bddbd02ad580e3811281a80327c36c1c44947b0a6c3c0d83632a50c0a485110c6409f1f06e9d45c2791726b0060a0007d4c01377012000bb86c026034018aa00a5b40380e82606c04819001c798c30f03645c848e921e0008698f0120640071e82606cd33174351386d00201a0f0110052da91807b0e2549142424308e90420a3f08001c0710f000434c7b4b0200240cf53004924093430080038f31828605007a470449142424308e90420a3f0800f4751420acd800f34c01533088cb810774472dbd02ae544038112c1c009c8418d26030b2c0ef0c01d10d31e43c0053449e84c0280701dc7c1ba49025d4c011450026b0060a00060240c8002ee1b18c81302ae042d5bc1076241ecb9014d3409b560381a80327c36c9d45c279172280019ac018000bb86c6321c0098d782645e8b91b2125518712aa56a4e139df2846559198406e5ec0201b21e0010980521a63f8f837686013a980214000cd600c68a04da9818696041a3814012064001776321adabb4d026139c587fb8c37ec986698602c500033580300027d0d6d580e17b06c655ab00b2864aa610df61e2aae384e82645dc585c2120764788a8381a9918d90040340380e21e0008698fe3e0dfa980214000cd600c68601004819,
0x4571ac0185cc0516f01627c03871008d3000a7a00562000000000590388044fa00ac90062e80140027a0045c0d600c286020388042ee001a60012e602850003b240181b0092de02c00588000044bb8002e6028bc8052e2034b780b0005d00286091c0380016f0161fc3500671402c0059200c1703500671402c0048e01c13ae300b000e2805906358030a18080e2010a080d06c0245000327a0393e8020005c4068df]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_7 : ¬ FormulaSat F_7 :=
  checkW_sound F_7 c_K_7 11 c_P_7 (by decide +kernel)

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 4 f_7 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_7 (List.range 16) (by decide) unsat_7

theorem e_2_0_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem e_4_0_0 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem e_1_0_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem e_1_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem e_6_0_0 : (fun x : Fin 4 → Bool => f_6 (insertBit ⟨0, by omega⟩ false x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem e_8_0_0 : (fun x : Fin 4 → Bool => f_8 (insertBit ⟨0, by omega⟩ false x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem e_5_0_0 : (fun x : Fin 5 → Bool => f_5 (insertBit ⟨0, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem e_5_0_1 : (fun x : Fin 5 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_8 := by
  funext x
  revert x
  decide +kernel
theorem e_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem e_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [e_2_0_0]; exact lower_3)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [e_4_0_0]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [e_1_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [e_1_0_1]; intro t ht; have := lower_4 t ht; omega)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_6 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [e_6_0_0]; exact lower_7)
theorem lower_8 : ∀ t : ℕ, HasCircuitSize 5 f_8 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_8 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [e_8_0_0]; exact lower_7)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 6 f_5 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_5 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [e_5_0_0]; intro t ht; have := lower_6 t ht; omega)
    (by rw [e_5_0_1]; intro t ht; have := lower_8 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (36 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (19 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (19 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [e_0_0_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [e_0_0_1]; intro t ht; have := lower_5 t ht; omega)

end PEqualNP.Outside.V_meta_100099__k10.Helpers

theorem PEqualNP.Outside.V_meta_100099__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439574841031703020961792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439574841031703020961792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100099__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_100099__k10.Helpers.lower_0⟩
