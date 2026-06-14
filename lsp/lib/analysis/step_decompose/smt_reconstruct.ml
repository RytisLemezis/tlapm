module ExprSet = Set.Make (struct
  type t = Smt_expr.t

  let compare = Smt_expr.compare
end)

module StringSet = Set.Make (String)

type rule =
  | And_elimination
  | Modus_ponens
  | Equivalence

type proof_step = {
  rule : rule;
  premises : string list;
  conclusion : Smt_expr.t;
  source_facts : string list;
}

type proof_plan = {
  steps : proof_step list;
  cost : int;
  used_fact_ids : StringSet.t;
}


let string_of_rule = function
  | And_elimination -> "and_elimination"
  | Modus_ponens -> "modus_ponens"
  | Equivalence -> "equivalence"

let plan_key plan =
  plan.steps
  |> List.map (fun step ->
         Fmt.str "%s:%s->%s" (string_of_rule step.rule)
           (String.concat "," step.premises)
           (Smt_expr.pretty step.conclusion))
  |> String.concat "|"

let choose_best = function
  | [] -> None
  | first :: rest ->
      Some
        (List.fold_left
           (fun best candidate ->
             let by_cost = Int.compare candidate.cost best.cost in
             if by_cost < 0 then candidate
             else if by_cost > 0 then best
             else if String.compare (plan_key candidate) (plan_key best) < 0 then candidate
             else best)
           first rest)

let rec pretty_for_comment expr =
  match expr with
  | Smt_expr.And (left, right) ->
      pretty_for_comment left
      ^ " /\\ "
      ^ pretty_for_comment right

  | Smt_expr.Implies (left, right) ->
      pretty_for_comment left
      ^ " => "
      ^ pretty_for_comment right

  | Smt_expr.Equiv (left, right) ->
      pretty_for_comment left
      ^ " <=> "
      ^ pretty_for_comment right

  | Smt_expr.Not value ->
      "~" ^ pretty_for_comment value

  | Smt_expr.Atom name ->
      name

let rec prove goal facts visited =
  if ExprSet.mem goal visited then None
  else
    let visited = ExprSet.add goal visited in
    let candidates = ref [] in
    facts
    |> List.iter (fun (fact : Smt_query.named_fact) ->
           if Smt_expr.equal fact.expr goal then
             let steps =
               match fact.derivation_rule with
               | Some Smt_query.And_elimination ->
                   [
                     {
                      rule = And_elimination;
                      premises =
                        [
                          pretty_for_comment fact.source_expr;
                        ];
                      conclusion = goal;
                      source_facts = [ fact.id ];
                    }
                   ]
               | None -> []
             in
             candidates :=
               {
                 steps;
                 cost = List.length steps;
                 used_fact_ids = StringSet.singleton fact.id;
               }
               :: !candidates);
    facts
    |> List.iter (fun (fact : Smt_query.named_fact) ->
           match fact.expr with
           | Smt_expr.Implies (premise, conclusion) when Smt_expr.equal conclusion goal -> (
               match prove premise facts visited with
               | None -> ()
               | Some premise_plan ->
                   let step =
                     {
                      rule = Modus_ponens;
                      premises =
                        [
                          pretty_for_comment premise;
                          pretty_for_comment fact.expr;
                        ];
                      conclusion = goal;
                      source_facts = [ fact.id ];
                    }
                   in
                   let steps = premise_plan.steps @ [ step ] in
                   candidates :=
                     {
                       steps;
                       cost = List.length steps;
                       used_fact_ids = StringSet.add fact.id premise_plan.used_fact_ids;
                     }
                     :: !candidates)
           | Smt_expr.Equiv (left, right) when Smt_expr.equal right goal ->
               add_equivalence_candidate ~premise:left ~goal ~fact facts visited candidates
           | Smt_expr.Equiv (left, right) when Smt_expr.equal left goal ->
               add_equivalence_candidate ~premise:right ~goal ~fact facts visited candidates
           | _ -> ());
    choose_best !candidates

and add_equivalence_candidate ~premise ~goal ~(fact : Smt_query.named_fact) facts visited
    candidates =
  match prove premise facts visited with
  | None -> ()
  | Some premise_plan ->
      let step =
        {
          rule = Equivalence;
          premises =
            [
              pretty_for_comment premise;
              pretty_for_comment fact.expr;
            ];
          conclusion = goal;
          source_facts = [ fact.id ];
        }
      in
      let steps = premise_plan.steps @ [ step ] in
      candidates :=
        {
          steps;
          cost = List.length steps;
          used_fact_ids = StringSet.add fact.id premise_plan.used_fact_ids;
        }
        :: !candidates

let reconstruct goal facts = prove goal facts ExprSet.empty
