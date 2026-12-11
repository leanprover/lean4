#!/usr/bin/env bash
# Fake file worker for `worker_exit_cut_message.lean`.
# It announces a message of 300000 bytes, writes the first part of the message and exits.

function read_message {
  local line length
  IFS= read -r line # `Content-Length: <length>\r`
  length="${line#Content-Length: }"
  length="${length%$'\r'}"
  IFS= read -r line # `\r`
  dd bs=1 count="$length" > /dev/null 2>&1
}

read_message # `initialize`
read_message # `textDocument/didOpen`

printf 'Content-Length: 300000\r\n\r\n'
printf '{"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"diagnostics":[{"message":"'
head -c 100000 /dev/zero | tr '\0' 'a'
exit 1
