/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
import Std
import Grove.Framework
import GroveStdlib.Common.Section

open Grove.Framework Widget

namespace GroveStdlib.Std.Libraries

def http : Section where
  id := "http"
  title := "HTTP"
  types := #[
    ``Std.Http.Version, ``Std.Http.Method, ``Std.Http.Extensions,
    ``Std.Http.URI.IsAllowedEncodedChars, ``Std.Http.URI.IsAllowedEncodedQueryChars,
    ``Std.Http.URI.EncodedString, ``Std.Http.URI.EncodedQueryString, ``Std.Http.URI.EncodedSegment,
    ``Std.Http.URI.EncodedFragment, ``Std.Http.URI.EncodedUserInfo,
    ``Std.Http.URI.EncodedQueryParam, ``Std.Http.URI.IsValidScheme, ``Std.Http.URI.Scheme,
    ``Std.Http.URI.UserInfo, ``Std.Http.URI.IsValidDomainName, ``Std.Http.URI.DomainName,
    ``Std.Http.URI.Host, ``Std.Http.URI.Port, ``Std.Http.URI.Authority, ``Std.Http.URI.Path,
    ``Std.Http.URI.Query, ``Std.Http.URI, ``Std.Http.URI.Builder, ``Std.Http.URI.Origin,
    ``Std.Http.URI.RelativeRef, ``Std.Http.URIReference, ``Std.Http.RequestTarget,
    ``Std.Http.URI.Config, ``Std.Http.Header.IsValidHeaderName, ``Std.Http.Header.Name,
    ``Std.Http.Header.IsValidHeaderValue, ``Std.Http.Header.Value, ``Std.Http.Header,
    ``Std.Http.Header.ContentLength, ``Std.Http.Header.TransferEncoding,
    ``Std.Http.Header.Connection, ``Std.Http.Header.Host, ``Std.Http.Header.Expect,
    ``Std.Http.Headers, ``Std.Http.Request.Head, ``Std.Http.Request, ``Std.Http.Request.Builder,
    ``Std.Http.IsValidReasonPhrase, ``Std.Http.CustomStatus, ``Std.Http.Status,
    ``Std.Http.Response.Head, ``Std.Http.Response, ``Std.Http.Response.Builder,
    ``Std.Http.Chunk.IsValidExtensionName, ``Std.Http.Chunk.ExtensionName,
    ``Std.Http.Chunk.IsValidExtensionValue, ``Std.Http.Chunk.ExtensionValue, ``Std.Http.Chunk,
    ``Std.Http.Trailer, ``Std.Http.Body.Length, ``Std.Http.Body, ``Std.Http.Body.ToByteArray,
    ``Std.Http.Body.FromByteArray, ``Std.Http.Body.Replayable, ``Std.Http.Body.Any,
    ``Std.Http.Body.Stream, ``Std.Http.Body.Stream.NextChunk, ``Std.Http.Body.Empty,
    ``Std.Http.Body.Full, ``Std.Http.Protocol.H1.Config, ``Std.Http.Protocol.H1.TakeResult,
    ``Std.Http.Protocol.H1.Direction, ``Std.Http.Protocol.H1.Message.Head,
    ``Std.Http.Protocol.H1.Error, ``Std.Http.Protocol.H1.Reader.BodyState,
    ``Std.Http.Protocol.H1.Reader.State, ``Std.Http.Protocol.H1.Reader,
    ``Std.Http.Protocol.H1.Rules.BodyMode, ``Std.Http.Protocol.H1.LineKind,
    ``Std.Http.Protocol.H1.LineScan.Phase, ``Std.Http.Protocol.H1.LineScan,
    ``Std.Http.Protocol.H1.BodyRead, ``Std.Http.Protocol.H1.Writer.BodyState,
    ``Std.Http.Protocol.H1.Writer.Framing, ``Std.Http.Protocol.H1.Writer.State,
    ``Std.Http.Protocol.H1.Writer,
    ``Std.Http.Protocol.H1.Event, ``Std.Http.Protocol.H1.RedirectBodyAction,
    ``Std.Http.Protocol.H1.RedirectPlan, ``Std.Http.Protocol.H1.RedirectOutcome,
    ``Std.Http.Protocol.H1.StepResult, ``Std.Http.Protocol.H1.PulledChunk,
    ``Std.Http.Protocol.H1.Machine, ``Std.Http.Config, ``Std.Http.Server.Handler,
    ``Std.Http.Server.Handler.ResponseBody, ``Std.Http.Server.StatelessHandler,
    ``Std.Http.Transport, ``Std.Http.Server.RemoteAddr, ``Std.Http.Server.Connection,
    ``Std.Http.Server.Driver.Stage, ``Std.Http.Server.Driver.Timer,
    ``Std.Http.Server.Driver.Arm, ``Std.Http.Server.Driver.Input,
    ``Std.Http.Server.Driver.Sources, ``Std.Http.Server.Driver.Command,
    ``Std.Http.Server.Driver.State, ``Std.Http.Server
  ]

end GroveStdlib.Std.Libraries
