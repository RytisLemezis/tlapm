type derivation_rule =
  | And_elimination

type named_fact = {
  id : string;
  expr : Smt_expr.t;
  source_id : string;
  source_expr : Smt_expr.t;
  derivation_rule : derivation_rule option;
}

let rec flatten_and = function
  | Smt_expr.And (left, right) ->
      flatten_and left @ flatten_and right

  | expr ->
      [ expr ]

let decompose_safe source_id expr =
  let original_expr = expr in

  match flatten_and expr with
  | [ part ] ->
      [
        {
          id = source_id;
          expr = part;
          source_id;
          source_expr = original_expr;
          derivation_rule = None;
        };
      ]

  | parts ->
      parts
      |> List.mapi (fun index part ->
             {
               id =
                 Fmt.str
                   "%s_%d"
                   source_id
                   (index + 1);

               expr = part;
               source_id;
               source_expr = original_expr;
               derivation_rule = Some And_elimination;
             })

let collect_atoms facts goal =
  let atoms =
    Smt_expr.collect_atoms goal
  in

  List.fold_left
    (fun acc fact ->
      Smt_expr.StringSet.union
        acc
        (Smt_expr.collect_atoms fact.expr))
    atoms
    facts

let build assumptions goal =
  let facts =
    assumptions
    |> List.map (fun (id, expr) ->
           decompose_safe id expr)
    |> List.flatten
  in

  let atoms =
    collect_atoms facts goal
  in

  let buffer =
    Buffer.create 1024
  in

  Buffer.add_string buffer
    "(set-logic ALL)\n";

  Buffer.add_string buffer
    "(set-option :produce-unsat-cores true)\n\n";

  atoms
  |> Smt_expr.StringSet.iter (fun atom ->
         Buffer.add_string buffer
           (Fmt.str
              "(declare-const %s Bool)\n"
              atom));

  Buffer.add_char buffer '\n';

  facts
  |> List.iter (fun fact ->
         Buffer.add_string buffer
           (Fmt.str
              "(assert (! %s :named %s))\n"
              (Smt_expr.to_smt2 fact.expr)
              fact.id));

  Buffer.add_string buffer
    (Fmt.str
       "(assert (! (not %s) :named GOAL_NEGATED))\n\n"
       (Smt_expr.to_smt2 goal));

  Buffer.add_string buffer
    "(check-sat)\n";

  Buffer.add_string buffer
    "(get-unsat-core)\n";

  (Buffer.contents buffer, facts)